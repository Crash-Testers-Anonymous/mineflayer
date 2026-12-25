const { Vec3 } = require('vec3')
const assert = require('assert')
const math = require('../math')
const conv = require('../conversions')
const { performance } = require('perf_hooks')
const { createDoneTask, createTask } = require('../promise_utils')

const { Physics, PlayerState } = require('prismarine-physics')

module.exports = inject

const PI = Math.PI
const PI_2 = Math.PI * 2
const PHYSICS_INTERVAL_MS = 50
const PHYSICS_TIMESTEP = PHYSICS_INTERVAL_MS / 1000 // 0.05

function inject (bot, { physicsEnabled, maxCatchupTicks }) {
  const PHYSICS_CATCHUP_TICKS = maxCatchupTicks ?? 4
  const world = { getBlock: (pos) => { return bot.blockAt(pos, false) } }
  const physics = Physics(bot.registry, world)

  const positionUpdateSentEveryTick = bot.supportFeature('positionUpdateSentEveryTick')
  const hasConfigurationState = bot.supportFeature('hasConfigurationState') // 1.20.2+

  bot.jumpQueued = false
  bot.jumpTicks = 0 // autojump cooldown

  const controlState = {
    forward: false,
    back: false,
    left: false,
    right: false,
    jump: false,
    sprint: false,
    sneak: false
  }
  let lastSentYaw = null
  let lastSentPitch = null
  let doPhysicsTimer = null
  let lastPhysicsFrameTime = null
  let shouldUsePhysics = false
  bot.physicsEnabled = physicsEnabled ?? true
  let deadTicks = 21

  const lastSent = {
    x: 0,
    y: 0,
    z: 0,
    yaw: 0,
    pitch: 0,
    onGround: false,
    time: 0,
    flags: { onGround: false, hasHorizontalCollision: false }
  }

  // 26.3's ServerGamePacketListenerImpl disconnects with "Invalid move player packet received" when a
  // move, look or teleport confirm carries NaN or a non-finite rotation, or when a second position-bearing
  // move arrives before the client's tick_end. Nothing here should produce either, but one NaN yaw is
  // enough to poison lastSentYaw for the rest of the session. So every such packet is checked on its way
  // out: a bad one is dropped (or, for a teleport confirm the server waits on, repaired), the bot's state
  // is put back to the last values the server accepted, and the caller is logged with the recent incoming
  // packets that touched the bot, once a minute per reason.
  const MOVE_FIELDS = ['x', 'y', 'z', 'yaw', 'pitch', 'yRot', 'xRot']
  const POSITION_PACKETS = new Set(['position', 'position_look'])
  const GUARDED_PACKETS = new Set([...POSITION_PACKETS, 'look', 'teleport_confirm', 'vehicle_move'])
  const guardsTickEnd = bot.supportFeature('sendsClientTickEndPacket')
  // 26.3+ servers take one position-bearing move per client tick (cleared by tick_end)
  const onePositionPerTick = bot.registry.version['>=']('26.3')
  const recentIncoming = []
  const lastGuardLog = {}
  let positionSinceTickEnd = false
  // The last position and rotation actually written (callers fill lastSent before the write, so it can hold
  // the very values the guard refuses).
  const lastGood = { x: 0, y: 0, z: 0, yaw: 0, pitch: 0 }
  for (const name of ['position', 'player_rotation', 'entity_velocity', 'explosion', 'add_entity_motion', 'sync_entity_position']) {
    bot._client.on(name, (packet) => {
      if ('entityId' in packet && packet.entityId !== bot.entity?.id) return
      recentIncoming.push(`${name} ${JSON.stringify(packet).slice(0, 200)}`)
      if (recentIncoming.length > 8) recentIncoming.shift()
    })
  }
  function guardLog (reason, name, params) {
    const now = Date.now()
    if (now - (lastGuardLog[reason] ?? 0) < 60000) return
    lastGuardLog[reason] = now
    const e = bot.entity
    console.warn(`[mineflayer] blocked ${name}: ${reason} ${JSON.stringify(params, (k, v) => typeof v === 'number' && !Number.isFinite(v) ? String(v) : v)}` +
      ` | entity pos=${e?.position} vel=${e?.velocity} yaw=${e?.yaw} pitch=${e?.pitch} lastSentYaw=${lastSentYaw} lastSentPitch=${lastSentPitch}` +
      ` | recent incoming: ${recentIncoming.join(' ; ')}\n${new Error('stack').stack}`)
  }
  function repairState () {
    const e = bot.entity
    Object.assign(lastSent, lastGood)
    if (!e) return
    if (![e.position.x, e.position.y, e.position.z].every(Number.isFinite)) {
      e.position.set(lastGood.x, lastGood.y, lastGood.z)
      e.velocity.set(0, 0, 0)
    } else if (![e.velocity.x, e.velocity.y, e.velocity.z].every(Number.isFinite)) {
      e.velocity.set(0, 0, 0)
    }
    if (!Number.isFinite(e.yaw)) e.yaw = conv.fromNotchianYaw(lastGood.yaw)
    if (!Number.isFinite(e.pitch)) e.pitch = conv.fromNotchianPitch(lastGood.pitch)
    if (!Number.isFinite(lastSentYaw)) lastSentYaw = e.yaw
    if (!Number.isFinite(lastSentPitch)) lastSentPitch = e.pitch
  }
  function stateIsFinite () {
    const e = bot.entity
    return [e.position.x, e.position.y, e.position.z, e.velocity.x, e.velocity.y, e.velocity.z, e.yaw, e.pitch, lastSentYaw ?? 0, lastSentPitch ?? 0].every(Number.isFinite)
  }
  // Returns the params to write (repaired for a teleport confirm), or null to drop the packet.
  function guardMove (name, params) {
    if (name === 'tick_end') positionSinceTickEnd = false
    if (!GUARDED_PACKETS.has(name)) return params
    const bad = MOVE_FIELDS.filter((f) => params[f] !== undefined && !Number.isFinite(params[f]))
    if (bad.length) {
      guardLog(`non-finite ${bad.join(',')}`, name, params)
      repairState()
      if (name !== 'teleport_confirm') return null
      // The server ignores every move until this teleport is confirmed, so it is repaired rather than dropped.
      params = { ...params, x: lastGood.x, y: lastGood.y, z: lastGood.z, yRot: lastGood.yaw, xRot: lastGood.pitch }
    }
    if (guardsTickEnd && POSITION_PACKETS.has(name)) {
      if (positionSinceTickEnd) {
        guardLog('second position before tick_end', name, params)
        return null
      }
      positionSinceTickEnd = true
    }
    for (const [from, to] of [['x', 'x'], ['y', 'y'], ['z', 'z'], ['yaw', 'yaw'], ['pitch', 'pitch'], ['yRot', 'yaw'], ['xRot', 'pitch']]) {
      if (params[from] !== undefined) lastGood[to] = params[from]
    }
    return params
  }
  // The check sits on the serializer, under every wrapper of client.write: a wrapper installed after
  // this plugin (Mindcraft's initBot had one that re-sent held-back moves from a timer) would otherwise
  // write past it. Each protocol state gets a new serializer, so it is hooked again on every change.
  function guardSerializer () {
    const serializer = bot._client.serializer
    if (!serializer || serializer.mineflayerMoveGuard) return
    serializer.mineflayerMoveGuard = true
    const write = serializer.write.bind(serializer)
    serializer.write = (packet, ...rest) => {
      const params = guardMove(packet.name, packet.params)
      if (params === null) return true
      return write(params === packet.params ? packet : { name: packet.name, params }, ...rest)
    }
  }
  guardSerializer()
  bot._client.on('state', guardSerializer)

  // This function should be executed each tick (every 0.05 seconds)
  // How it works: https://gafferongames.com/post/fix_your_timestep/

  // WARNING: THIS IS NOT ACCURATE ON WINDOWS (15.6 Timer Resolution)
  // use WSL or switch to Linux
  // see: https://discord.com/channels/413438066984747026/519952494768685086/901948718255833158
  let timeAccumulator = 0
  let catchupTicks = 0
  function doPhysics () {
    const now = performance.now()
    const deltaSeconds = (now - lastPhysicsFrameTime) / 1000
    lastPhysicsFrameTime = now

    timeAccumulator += deltaSeconds
    catchupTicks = 0
    while (timeAccumulator >= PHYSICS_TIMESTEP) {
      tickPhysics(now)
      timeAccumulator -= PHYSICS_TIMESTEP
      catchupTicks++
      if (catchupTicks >= PHYSICS_CATCHUP_TICKS) break
    }
    // Whole ticks past the cap are dropped, never replayed: the accumulator holds less than one tick here.
    timeAccumulator %= PHYSICS_TIMESTEP
  }

  // 1.21.2+ clients end every tick with a tick_end packet, sent after that tick's movement packet
  const sendsTickEnd = bot.supportFeature('sendsClientTickEndPacket')

  function tickPhysics (now) {
    if (bot._client.state !== 'play') return // do nothing outside of the play state (e.g. server transfer configuration phase)
    const answeredTeleport = flushReplies()
    if (!bot.entity?.position) return // entity not ready
    // A NaN that reached the bot's own state (a look at a bad point, a bad packet) would otherwise stay
    // there: the physics carries it from yaw into position and nothing below ever sends a move again.
    if (shouldUsePhysics && !stateIsFinite()) {
      const e = bot.entity
      guardLog('non-finite bot state', 'tick', { pos: e.position, vel: e.velocity, yaw: e.yaw, pitch: e.pitch })
      repairState()
    }
    if (!Number.isFinite(bot.entity.position.x)) return // entity not ready
    if (bot.blockAt(bot.entity.position) != null) { // otherwise the chunk is unloaded: no simulation
      if (bot.physicsEnabled && shouldUsePhysics) {
        physics.simulatePlayer(new PlayerState(bot, controlState), world).apply(bot)
        bot.emit('physicsTick')
        bot.emit('physicTick') // Deprecated, only exists to support old plugins. May be removed in the future
      }
      // Paper 26.3 accepts at most one position-bearing packet per client tick (vanilla 26.3 and 26.4 keep
      // the same receivedMovementThisTick check). A queued teleport reply already sent position_look in this tick.
      if (shouldUsePhysics && !(onePositionPerTick && answeredTeleport)) {
        updatePosition(now)
      }
    }
    if (sendsTickEnd) bot._client.write('tick_end', {})
  }

  // remove this when 'physicTick' is removed
  bot.on('newListener', (name) => {
    if (name === 'physicTick') console.warn('Mineflayer detected that you are using a deprecated event (physicTick)! Please use this event (physicsTick) instead.')
  })

  function cleanup () {
    clearInterval(doPhysicsTimer)
    doPhysicsTimer = null
    cancelRespawnReply()
    clearTimeout(replyTimer)
    replyTimer = null
    pendingReplies.length = 0
  }

  function sendPacketPosition (position, onGround) {
    // sends data, no logic
    if (bot._client.state !== 'play') return
    if (!Number.isFinite(position.x) || !Number.isFinite(position.y) || !Number.isFinite(position.z)) return
    const oldPos = new Vec3(lastSent.x, lastSent.y, lastSent.z)
    lastSent.x = position.x
    lastSent.y = position.y
    lastSent.z = position.z
    lastSent.onGround = onGround
    lastSent.flags = { onGround, hasHorizontalCollision: undefined } // 1.21.3+
    bot._client.write('position', lastSent)
    bot.emit('move', oldPos)
  }

  function sendPacketLook (yaw, pitch, onGround) {
    // sends data, no logic
    if (bot._client.state !== 'play') return
    const oldPos = new Vec3(lastSent.x, lastSent.y, lastSent.z)
    lastSent.yaw = yaw
    lastSent.pitch = pitch
    lastSent.onGround = onGround
    lastSent.flags = { onGround, hasHorizontalCollision: undefined } // 1.21.3+
    bot._client.write('look', lastSent)
    bot.emit('move', oldPos)
  }

  function sendPacketPositionAndLook (position, yaw, pitch, onGround) {
    // sends data, no logic
    if (bot._client.state !== 'play') return
    if (!Number.isFinite(position.x) || !Number.isFinite(position.y) || !Number.isFinite(position.z)) return
    const oldPos = new Vec3(lastSent.x, lastSent.y, lastSent.z)
    lastSent.x = position.x
    lastSent.y = position.y
    lastSent.z = position.z
    lastSent.yaw = yaw
    lastSent.pitch = pitch
    lastSent.onGround = onGround
    lastSent.flags = { onGround, hasHorizontalCollision: undefined } // 1.21.3+
    bot._client.write('position_look', lastSent)
    bot.emit('move', oldPos)
  }

  function deltaYaw (yaw1, yaw2) {
    let dYaw = (yaw1 - yaw2) % PI_2
    if (dYaw < -PI) dYaw += PI_2
    else if (dYaw > PI) dYaw -= PI_2

    return dYaw
  }

  // returns false if bot should send position packets
  function isEntityRemoved () {
    if (bot.isAlive === true) deadTicks = 0
    if (bot.isAlive === false && deadTicks <= 20) deadTicks++
    if (deadTicks >= 20) return true
    return false
  }

  function updatePosition (now) {
    // Only send updates for 20 ticks after death
    if (isEntityRemoved()) return
    // Don't send position with invalid coordinates (NaN after death)
    if (!Number.isFinite(bot.entity.position.x)) return

    // Increment the yaw in baby steps so that notchian clients (not the server) can keep up.
    const dYaw = deltaYaw(bot.entity.yaw, lastSentYaw)
    const dPitch = bot.entity.pitch - (lastSentPitch || 0)

    // Vanilla doesn't clamp yaw, so we don't want to do it either
    const maxDeltaYaw = PHYSICS_TIMESTEP * physics.yawSpeed
    const maxDeltaPitch = PHYSICS_TIMESTEP * physics.pitchSpeed
    lastSentYaw += math.clamp(-maxDeltaYaw, dYaw, maxDeltaYaw)
    lastSentPitch += math.clamp(-maxDeltaPitch, dPitch, maxDeltaPitch)

    const yaw = Math.fround(conv.toNotchianYaw(lastSentYaw))
    const pitch = Math.fround(conv.toNotchianPitch(lastSentPitch))
    const position = bot.entity.position
    const onGround = bot.entity.onGround

    // Only send a position update if necessary, select the appropriate packet
    const positionUpdated = lastSent.x !== position.x || lastSent.y !== position.y || lastSent.z !== position.z ||
      // Send a position update every second, even if no other update was made
      // This function rounds to the nearest 50ms (or PHYSICS_INTERVAL_MS) and checks if a second has passed.
      (Math.round((now - lastSent.time) / PHYSICS_INTERVAL_MS) * PHYSICS_INTERVAL_MS) >= 1000
    const lookUpdated = lastSent.yaw !== yaw || lastSent.pitch !== pitch

    if (positionUpdated && lookUpdated) {
      sendPacketPositionAndLook(position, yaw, pitch, onGround)
      lastSent.time = now // only reset if positionUpdated is true
    } else if (positionUpdated) {
      sendPacketPosition(position, onGround)
      lastSent.time = now // only reset if positionUpdated is true
    } else if (lookUpdated) {
      sendPacketLook(yaw, pitch, onGround)
    } else if (positionUpdateSentEveryTick || onGround !== lastSent.onGround) {
      // For versions < 1.12, one player packet should be sent every tick
      // for the server to update health correctly
      // For versions >= 1.12, onGround !== lastSent.onGround should be used, but it doesn't ever trigger outside of login
      bot._client.write('flying', {
        onGround: bot.entity.onGround,
        flags: { onGround: bot.entity.onGround, hasHorizontalCollision: undefined } // 1.21.3+
      })
    }

    lastSent.onGround = bot.entity.onGround // onGround is always set
  }

  bot.physics = physics

  function getEffectLevel (mcData, effectName, effects) {
    const effectDescriptor = mcData.effectsByName[effectName]
    if (!effectDescriptor) {
      return 0
    }
    const effectInfo = effects[effectDescriptor.id]
    if (!effectInfo) {
      return 0
    }
    return effectInfo.amplifier + 1
  }

  bot.elytraFly = async () => {
    if (bot.entity.elytraFlying) {
      throw new Error('Already elytra flying')
    } else if (bot.entity.onGround) {
      throw new Error('Unable to fly from ground')
    } else if (bot.entity.isInWater) {
      throw new Error('Unable to elytra fly while in water')
    }

    const mcData = require('minecraft-data')(bot.version)
    if (getEffectLevel(mcData, 'Levitation', bot.entity.effects) > 0) {
      throw new Error('Unable to elytra fly with levitation effect')
    }

    const torsoSlot = bot.getEquipmentDestSlot('torso')
    const item = bot.inventory.slots[torsoSlot]
    if (item == null || item.name !== 'elytra') {
      throw new Error('Elytra must be equip to start flying')
    }
    bot._client.write('entity_action', {
      entityId: bot.entity.id,
      actionId: 'start_fall_flying',
      jumpBoost: 0
    })
  }

  bot.setControlState = (control, state) => {
    assert.ok(control in controlState, `invalid control: ${control}`)
    assert.ok(typeof state === 'boolean', `invalid state: ${state}`)
    if (controlState[control] === state) return
    controlState[control] = state
    if (control === 'jump' && state) {
      bot.jumpQueued = true
    } else if (control === 'sprint') {
      bot._client.write('entity_action', {
        entityId: bot.entity.id,
        actionId: state ? 'start_sprinting' : 'stop_sprinting',
        jumpBoost: 0
      })
    } else if (control === 'sneak') {
      if (bot.supportFeature('newPlayerInputPacket')) {
        // In 1.21.6+, sneak is handled via player_input packet
        bot._client.write('player_input', {
          inputs: {
            shift: state
          }
        })
      } else {
        // Legacy entity_action approach for older versions
        bot._client.write('entity_action', {
          entityId: bot.entity.id,
          actionId: state ? 'start_sneaking' : 'stop_sneaking',
          jumpBoost: 0
        })
      }
    }
  }

  bot.getControlState = (control) => {
    assert.ok(control in controlState, `invalid control: ${control}`)
    return controlState[control]
  }

  bot.clearControlStates = () => {
    for (const control in controlState) {
      bot.setControlState(control, false)
    }
  }

  bot.controlState = {}

  for (const control of Object.keys(controlState)) {
    Object.defineProperty(bot.controlState, control, {
      enumerable: true,
      get () {
        return controlState[control]
      },
      set (state) {
        bot.setControlState(control, state)
        return state
      }
    })
  }

  let lookingTask = createDoneTask()

  bot.on('move', () => {
    if (!lookingTask.done && Math.abs(deltaYaw(bot.entity.yaw, lastSentYaw)) < 0.001) {
      lookingTask.finish()
    }
  })

  bot._client.on('explosion', explosion => {
    // TODO: emit an explosion event with more info
    if (bot.physicsEnabled && bot.game.gameMode !== 'creative') {
      if (explosion.playerKnockback) { // 1.21.3+
        // Fixes issue #3635
        bot.entity.velocity.x += explosion.playerKnockback.x
        bot.entity.velocity.y += explosion.playerKnockback.y
        bot.entity.velocity.z += explosion.playerKnockback.z
      }
      if ('playerMotionX' in explosion) {
        bot.entity.velocity.x += explosion.playerMotionX
        bot.entity.velocity.y += explosion.playerMotionY
        bot.entity.velocity.z += explosion.playerMotionZ
      }
    }
  })

  // 26.4+ (addEntityMotionPacket): the explosion knockback for the entity the player controls comes as
  // add_entity_motion, an impulse added to its velocity (ServerExplosion), instead of explosion.playerKnockback.
  bot._client.on('add_entity_motion', (packet) => {
    if (packet.entityId !== bot.entity?.id) return
    if (bot.physicsEnabled && bot.game.gameMode !== 'creative') {
      bot.entity.velocity.x += packet.impulse.x
      bot.entity.velocity.y += packet.impulse.y
      bot.entity.velocity.z += packet.impulse.z
    }
  })

  bot.look = async (yaw, pitch, force) => {
    if (!lookingTask.done) {
      lookingTask.finish() // finish the previous one
    }
    lookingTask = createTask()

    // this is done to bypass certain anticheat checks that detect the player's sensitivity
    // by calculating the gcd of how much they move the mouse each tick
    const sensitivity = conv.fromNotchianPitch(0.15) // this is equal to 100% sensitivity in vanilla
    const yawChange = Math.round((yaw - bot.entity.yaw) / sensitivity) * sensitivity
    const pitchChange = Math.round((pitch - bot.entity.pitch) / sensitivity) * sensitivity

    if (yawChange === 0 && pitchChange === 0) {
      return
    }

    bot.entity.yaw += yawChange
    bot.entity.pitch += pitchChange

    if (force) {
      lastSentYaw = yaw
      lastSentPitch = pitch
      return
    }

    await lookingTask.promise
  }

  bot.lookAt = async (point, force) => {
    const delta = point.minus(bot.entity.position.offset(0, bot.entity.eyeHeight, 0))
    const yaw = Math.atan2(-delta.x, -delta.z)
    const groundDistance = Math.sqrt(delta.x * delta.x + delta.z * delta.z)
    const pitch = Math.atan2(delta.y, groundDistance)
    await bot.look(yaw, pitch, force)
  }

  // 1.21.3+
  bot._client.on('player_rotation', (packet) => {
    // 26.3 adds relativeYaw/relativePitch: the value is then a delta on the current rotation.
    const yaw = (packet.relativeYaw ? conv.toNotchianYaw(bot.entity.yaw) : 0) + packet.yaw
    const pitch = (packet.relativePitch ? conv.toNotchianPitch(bot.entity.pitch) : 0) + packet.pitch
    bot.entity.yaw = conv.fromNotchianYaw(yaw)
    bot.entity.pitch = conv.fromNotchianPitch(pitch)
  })

  // player position and look (clientbound)
  // The vanilla client hands every play packet to the client thread, which drains the queue at the
  // start of a tick (PacketUtils.ensureRunningOnSameThread) and writes each reply as the packet is
  // handled. So a teleport is answered at most once per tick however fast the server sends them,
  // and replies to different packets (a pong, a teleport confirm) leave in packet arrival order.
  const pendingReplies = []
  let replyTimer = null

  function flushReplies () {
    clearTimeout(replyTimer)
    replyTimer = null
    if (bot._client.state !== 'play') return false
    let answeredTeleport = false
    while (pendingReplies.length) {
      const reply = pendingReplies.shift()
      reply()
      answeredTeleport ||= reply.teleport === true
    }
    return answeredTeleport
  }

  bot._replyOnNextTick = (reply) => {
    pendingReplies.push(reply)
    // While no tick is running (the login packet starts it) a reply waits at most one tick.
    if (doPhysicsTimer === null && replyTimer === null) replyTimer = setTimeout(flushReplies, PHYSICS_INTERVAL_MS)
  }
  // The teleport's state is applied as the packet arrives, like the handlers around it
  // (player_rotation, entity_velocity), so a later packet is not overwritten by an earlier teleport.
  // Only the reply waits for the next tick, carrying the values this teleport set.
  bot._client.on('position', (packet) => {
    // A newer teleport supersedes the one a deferred reply would answer.
    cancelRespawnReply()
    // Is this necessary? Feels like it might wrongly overwrite hitbox size sometimes
    // e.g. when crouching/crawling/swimming. Can someone confirm?
    bot.entity.height = 1.8

    const vel = bot.entity.velocity
    const pos = bot.entity.position
    let newYaw, newPitch

    // Note: 1.20.5+ uses a bitflags object, older versions use a bitmask number
    if (typeof packet.flags === 'object') {
      // Modern path with bitflags object
      // Velocity is only set to 0 if the flag is not set, otherwise keep current velocity
      vel.set(
        packet.flags.x ? vel.x : 0,
        packet.flags.y ? vel.y : 0,
        packet.flags.z ? vel.z : 0
      )
      // If flag is set, then the corresponding value is relative, else it is absolute
      pos.set(
        packet.flags.x ? (pos.x + packet.x) : packet.x,
        packet.flags.y ? (pos.y + packet.y) : packet.y,
        packet.flags.z ? (pos.z + packet.z) : packet.z
      )
      newYaw = (packet.flags.yaw ? conv.toNotchianYaw(bot.entity.yaw) : 0) + packet.yaw
      newPitch = (packet.flags.pitch ? conv.toNotchianPitch(bot.entity.pitch) : 0) + packet.pitch
    } else {
      // Legacy path with bitmask number
      // Velocity is only set to 0 if the flag is not set, otherwise keep current velocity
      vel.set(
        packet.flags & 1 ? vel.x : 0,
        packet.flags & 2 ? vel.y : 0,
        packet.flags & 4 ? vel.z : 0
      )
      // If flag is set, then the corresponding value is relative, else it is absolute
      pos.set(
        packet.flags & 1 ? (pos.x + packet.x) : packet.x,
        packet.flags & 2 ? (pos.y + packet.y) : packet.y,
        packet.flags & 4 ? (pos.z + packet.z) : packet.z
      )
      newYaw = (packet.flags & 8 ? conv.toNotchianYaw(bot.entity.yaw) : 0) + packet.yaw
      newPitch = (packet.flags & 16 ? conv.toNotchianPitch(bot.entity.pitch) : 0) + packet.pitch
    }

    bot.entity.yaw = conv.fromNotchianYaw(newYaw)
    bot.entity.pitch = conv.fromNotchianPitch(newPitch)
    bot.jumpTicks = 0

    const teleportPos = pos.clone()
    const reply = () => answerTeleport(packet.teleportId, teleportPos, newYaw, newPitch)
    reply.teleport = true
    // Two teleports in one tick (join + /tp, say): only the newest one is awaited by the server. 26.3 kicks
    // ("Invalid move player packet received") when the stale one is still confirmed with its old position.
    // Older servers ignore a stale id, and every queued teleport keeps its reply, in arrival order.
    if (bot.supportFeature('teleportConfirmHasPosition')) {
      for (let i = pendingReplies.length - 1; i >= 0; i--) {
        if (pendingReplies[i].teleport) pendingReplies.splice(i, 1)
      }
    }
    bot._replyOnNextTick(reply)
  })

  function answerTeleport (teleportId, pos, yaw, pitch) {
    if (bot.supportFeature('teleportUsesOwnPacket')) {
      // 26.3+ (protocol 777): accept_teleportation echoes back the resolved position/rotation, not just the id
      // (the server kicks with "Failed to decode packet 'serverbound/minecraft:accept_teleportation'" otherwise).
      // Older versions only serialize teleportId, so the extra fields are ignored there.
      bot._client.write('teleport_confirm', { teleportId, x: pos.x, y: pos.y, z: pos.z, yRot: yaw, xRot: pitch })
    }

    const confirmMove = () => {
      shouldUsePhysics = true
      lastSentYaw = conv.fromNotchianYaw(yaw)
      lastSentPitch = conv.fromNotchianPitch(pitch)
      bot.emit('forcedMove')
    }

    // After death/respawn, delay the forced position_look response.
    // Sending it immediately causes "Invalid move player packet" kicks
    // on older servers, but the server needs it to complete the respawn.
    if (respawnTimer > 0 && Date.now() - respawnTimer < 2000) {
      respawnTimer = 0 // only delay once
      respawnReply = setTimeout(() => {
        respawnReply = null
        const completeRespawn = () => {
          sendPacketPositionAndLook(pos, yaw, pitch, false)
          confirmMove()
        }
        if (onePositionPerTick) {
          // Keep the delayed reply inside a physics tick, before tick_end.
          // A timer callback can otherwise race that tick's normal position.
          completeRespawn.teleport = true
          bot._replyOnNextTick(completeRespawn)
        } else {
          completeRespawn()
        }
      }, 1500)
      return
    }

    sendPacketPositionAndLook(pos, yaw, pitch, false)
    confirmMove()
  }

  bot.waitForTicks = async function (ticks) {
    if (ticks <= 0) return
    await new Promise((resolve, reject) => {
      // Assuming 20 ticks per second, add extra time for lag
      const timeout = setTimeout(() => {
        bot.removeListener('physicsTick', tickListener)
        reject(new Error(`Timeout waiting for ${ticks} ticks after ${(ticks * 50 + 5000)}ms`))
      }, ticks * 50 + 5000) // 50ms per tick + 5s buffer

      const tickListener = () => {
        ticks--
        if (ticks === 0) {
          clearTimeout(timeout)
          bot.removeListener('physicsTick', tickListener)
          resolve()
        }
      }

      bot.on('physicsTick', tickListener)
    })
  }

  let respawnTimer = 0
  // The deferred respawn reply answers one teleport of the current play session. The server only
  // accepts a reply to its latest teleport, and once the client leaves play (start_configuration)
  // or a new session begins (login) the position it carries means nothing to the server and the
  // play-state packet cannot be written anyway.
  let respawnReply = null
  function cancelRespawnReply () {
    clearTimeout(respawnReply)
    respawnReply = null
  }
  bot.on('mount', () => { shouldUsePhysics = false })
  bot.on('death', () => {
    shouldUsePhysics = false
    respawnTimer = Date.now()
  })
  bot.on('respawn', () => {
    shouldUsePhysics = false
    // A teleport queued before the respawn positioned the bot in the old world; answering it now
    // would turn physics back on before the server has placed the bot in the new one. Pongs stay
    // queued, as transaction-ordering anticheats expect every ping answered in order.
    for (let i = pendingReplies.length - 1; i >= 0; i--) {
      if (pendingReplies[i].teleport) pendingReplies.splice(i, 1)
    }
  })
  bot.on('login', () => {
    shouldUsePhysics = false
    cancelRespawnReply()
    // A reply still queued here belongs to the world the bot just left, and its id means nothing
    // to the server it is about to talk to.
    pendingReplies.length = 0
    if (doPhysicsTimer === null) {
      lastPhysicsFrameTime = performance.now()
      doPhysicsTimer = setInterval(doPhysics, PHYSICS_INTERVAL_MS)
    }
  })
  // A proxy (e.g. Velocity) transferring us to another server makes the client
  // re-enter the configuration phase, during which play-state movement packets
  // are not allowed. Physics is re-enabled by the position packet handler once
  // the server finishes configuration and play resumes.
  if (hasConfigurationState) {
    bot._client.on('start_configuration', () => {
      shouldUsePhysics = false
      cancelRespawnReply()
    })
  }
  // Replies queued in play are meaningless once the client leaves it (e.g. reconfiguration).
  bot._client.on('state', (state) => {
    if (state !== 'play') pendingReplies.length = 0
  })
  bot.on('end', cleanup)
}
