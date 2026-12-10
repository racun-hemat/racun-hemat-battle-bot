// racun-hemat controller v39 for battle.training Armor, Season 3 (s3.0.1).
// v39 (2026-12-09, v38 cup loss 4fac 0-2 vs 3MBT split): centre trade
// lost on hull facing — armour [20,10,4] vs 45-dmg shells (front 25,
// side 35, rear 41); the parked pair faced our approach (our hits 25)
// while our orbit/reverse presented side+rear (their hits 35/41), and
// the lead MBT ate both volleys solo on entry. Fixes: front-arc-edge
// hull steer in the centre trade (scoped to 3+ armour memory — unscoped
// flipped starter mirror seeds), paired-entry sync hold (time-boxed to
// opens+250; unscoped deadlocked past the pEB window), crippled-band
// clear-lane fire vs scout-contested centre, disengage settle on a
// finishable target. Prior version history: see tuning notes v13-v38.
const FP = 65536;
const FULL = 4096;
const DRAFT_PICK = ["mbt", "mbt", "scout", "scout"];

let R = null;          // rules
let MAP = null;        // map
let SIDE = 0;
let W = 0, H = 0;
let pass = null;       // Uint8Array passable per tile
let cost = null;       // Int32Array move cost per tile
let groundH = null;    // street-level height per tile (ground[] on city/bridge, else heights)
let objectives = [];   // [{x,y,radius,weight, idx, centre:boolean, fireTiles:[[x,y]...]}]
let centreIdx = -1, nearFlankIdx = -1, farFlankIdx = -1;
let spawnPt = [0, 0], enemySpawnPt = [0, 0];
let centreOpens = 500;
let coverTiles = [];          // [tx,ty] forest / building-shadow tiles for lock-breaking
let memory = new Map();       // enemy id -> {x,y,heading,speed,kind,hpFrac,last}
let seen41 = new Map();       // v41: long-trust enemy sightings (1500t) for lone-armour endgame reads
let unitState = new Map();    // own id -> {path, pi, goalTile, backoffUntil, role}
let repathQueue = [];
let tickNow = 0;
let centreHeldSince = -1; // tick since enemy started holding centre (-1 = not held)
let objHeldSince = [];    // per-objective tick since enemy sole-held it (-1 = not held)
let lastCentreContact = -999; // last tick any enemy near centre was visible (spotter health)
let lastScoreVal = 0, lastScoreTick = 0; // score-freeze breaker state
let flankQuietSince = -1; // tick since enemy armour left our near flank
let flankTasks = [];      // v9: sticky flank-contest assignments [{unitId, idx, since}]
let pairTgt48Id = null;   // v48 turret pair-focus hysteresis target id
  let flankFinishCache48 = null, flankFinishTick48 = -999;
let pairTgt48Last = -999; // v48 last tick pair focus was active
let flankTaskFail = null; // v9: nav-fail blacklist {unitId, idx, until}
let flankDeaths = {};     // v22: flank idx -> {tick, hpFrac} when a tasked unit died there vs an armour holder
let seenEnemyKinds34 = new Set(); // v34: enemy kinds ever sighted (draft inference for unknown flank holders)
let flankLeakCum34 = {}; // v34: per-flank cumulative sole-hold ticks (slow decay) for roaming holders
let centreEmptySince = -1; // tick since centre started leaking with nobody friendly inside
let blindShells = 0;      // rotating blind-fire aim index
let dutyIds = null;       // persistent duty assignment by unit id (transfers only on death)
let clearDist = null;     // Float32Array: chamfer distance (tiles) from tile centre to nearest impassable tile centre
let wedgeUntil = new Map(); // tile idx -> tick until which A* treats it as costly (hull wedge memory)
let wedgeArr = null; // v20: typed-array mirror of wedgeUntil for the A* inner loop (Map.get per neighbour was a QuickJS budget sink); wedgeArr[idx] = until-tick, 0 = none
function wedgeSet(idx, until) { wedgeUntil.set(idx, until); if (wedgeArr) wedgeArr[idx] = until; }
function wedgeDel(idx) { wedgeUntil.delete(idx); if (wedgeArr) wedgeArr[idx] = 0; }
function wedgeClear() { wedgeUntil.clear(); if (wedgeArr) wedgeArr.fill(0); }
let usHeldCentreSince = -1; // tick since we sole-held centre (-1 = not held by us)
let lastShellTick = -9999; // last tick an artillery shell warning was seen (arty fires from
let lastShellImpact = null; // beyond sensor range, so shells are our only arty signal)
// v27: blind missile fire — a friendly armour hull losing >=40hp in one tick
// with no missile contact and no artillery warning is taking drone-spotted
// missile fire from outside our sensor/LOS envelope (c578: 120hp volleys
// every ~200t, zero missile contacts all game). B2's hunt is memory-gated,
// so without a contact the hunt never starts; blindFire is the memory-free
// trigger for a search sweep + victim relief.
let prevFriendHp = new Map();
let blindFire = null; // {tick, id, x, y} of the latest blind-fire victim
let bigDrops44 = []; // v44: team one-tick drops >=42 (missile-only single-shell signature)
let strongSig44Tick = -1e9; // v44: last strong-signature blind arm
let hpHist42 = new Map(); // v42: per-armour hp ring (last ~120t) for window-drop blind detection
let blindHit47 = null; // v47: last missile-signature blind hit {tick,id,x,y,centers,half} — aspect bearing cone

// ---------- small helpers ----------
function dist(ax, ay, bx, by) { return Math.hypot(bx - ax, by - ay); }
function distT(ax, ay, bx, by) { return Math.hypot(bx - ax, by - ay) / FP; }
function angleTo(ax, ay, bx, by) { return Math.round((Math.atan2(by - ay, bx - ax) / (2 * Math.PI)) * FULL) & (FULL - 1); }
function angDiff(a, b) { let d = (b - a) & (FULL - 1); return d > FULL / 2 ? d - FULL : d; }
function clamp(v, lo, hi) { return v < lo ? lo : v > hi ? hi : v; }
function tileOf(x, y) { return [Math.floor(x / FP), Math.floor(y / FP)]; }
function tileCentre(tx, ty) { return [tx * FP + FP / 2, ty * FP + FP / 2]; }
function inMap(tx, ty) { return tx >= 0 && ty >= 0 && tx < W && ty < H; }
function passAt(tx, ty) { return inMap(tx, ty) && pass[ty * W + tx] === 1; }
function heightAt(tx, ty) { return inMap(tx, ty) ? groundH[ty * W + tx] : 0; }
function velOf(c) {
  const r = (c.heading / FULL) * 2 * Math.PI;
  return [Math.cos(r) * c.speed, Math.sin(r) * c.speed]; // FP per tick
}
function predictPos(c, ticks) {
  const v = velOf(c);
  return [c.x + v[0] * ticks, c.y + v[1] * ticks];
}

// ---------- A* over the tile grid (8-dir, corner rule, terrain costs) ----------
const DIRS = [[1, 0, 10], [-1, 0, 10], [0, 1, 10], [0, -1, 10], [1, 1, 14], [1, -1, 14], [-1, 1, 14], [-1, -1, 14]];
const DIRSX = [1, -1, 0, 0, 1, 1, -1, -1], DIRSY = [0, 0, 1, -1, 1, -1, 1, -1], DIRSC = [10, 10, 10, 10, 14, 14, 14, 14];
// reused A* scratch buffers (allocated once in hello) to avoid per-call allocation spikes.
// v15: cleanup runs at astar ENTRY over the previous search's touched list (aTouchedN
// persists across calls), not at exit. The ladder's QuickJS interrupt can abort tick()
// mid-A* (m_1508a98ec492: null orders at t43/t2605); v13's exit cleanup then never ran,
// leaving aClosed=1/aG stale on every tile the aborted search had touched — touch()
// never re-registered them, so those tiles stayed closed in ALL later searches and A*
// returned null/partial from any start tile inside the poisoned set (MBTs direct-steered
// into the city wall for ~2000t, 0 pts, 0-40038 shutout). Entry cleanup is idempotent
// and every tile is registered in aTouched BEFORE it is mutated, so an abort anywhere
// (mid-search or mid-cleanup) leaves the next call able to restore pristine arrays.
let aG = null, aCame = null, aClosed = null, aHeapF = null, aHeapI = null, aTouched = null, aTouchedN = 0;
let lastAstarGuard = 0;
let tickExpansions46 = 0;
let lastTick49 = null, dt49 = 1; // v49: wall-tick delta for drop-robust counters
function astar(sx, sy, gx, gy, minClearDist, capMul, unitBlock) {
  minClearDist = minClearDist || 0;
  if (!passAt(gx, gy)) {
    let found = null;
    for (let r = 1; r <= 4 && !found; r++) {
      for (let dy = -r; dy <= r && !found; dy++) for (let dx = -r; dx <= r; dx++) {
        if (passAt(gx + dx, gy + dy)) { found = [gx + dx, gy + dy]; break; }
      }
    }
    if (!found) return null;
    gx = found[0]; gy = found[1];
  }
  if (sx === gx && sy === gy) return [[gx, gy]];
  // v20 micro-optimised inner loop (semantics identical to v15: same neighbour order,
  // same heap comparisons/tie-breaking, same costs — only cheaper per expansion in
  // QuickJS: locals hoisted, DIRS unrolled to parallel arrays, hOct/push/pop/touch
  // inlined, pass checks inlined, wedge cost read from wedgeArr instead of Map.get).
  const passL = pass, costL = cost, cdL = clearDist, gL = aG, cameL = aCame, closedL = aClosed;
  const heapF = aHeapF, heapI = aHeapI, wedgeL = wedgeArr, WL = W, HL = H;
  const kH = MAP.family === "city" ? 11 : 8;
  const sIdx = sy * WL + sx, gIdx = gy * WL + gx;
  // v15 entry cleanup: reset whatever the previous search touched (interrupt-safe:
  // every tile is registered in aTouched BEFORE it is mutated, cleanup is idempotent)
  for (let i = 0; i < aTouchedN; i++) { const idx = aTouched[i]; gL[idx] = 0x3fffffff; closedL[idx] = 0; }
  aTouchedN = 0;
  if (gL[sIdx] === 0x3fffffff && closedL[sIdx] === 0) aTouched[aTouchedN++] = sIdx;
  gL[sIdx] = 0; cameL[sIdx] = -1;
  let heapN = 0;
  {
    const dx0 = sx > gx ? sx - gx : gx - sx, dy0 = sy > gy ? sy - gy : gy - sy;
    heapF[0] = kH * ((dx0 > dy0 ? dx0 : dy0) + 0.4142 * (dx0 < dy0 ? dx0 : dy0));
    heapI[0] = sIdx; heapN = 1;
  }
  let guard = 0;
  let bestIdx = sIdx, bestH = heapF[0];
  let result = null;
  const cap = Math.round((MAP.family === "city" ? 1200 : 1100) * (capMul || 1));
  const buildPath = (end) => {
    const path = [];
    let c = end;
    while (c !== -1) { path.push([c % WL, Math.floor(c / WL)]); c = cameL[c]; }
    path.reverse();
    return path;
  };
  while (heapN > 0 && guard++ < cap) {
    // pop (inlined; same sift comparisons as v15)
    const cur = heapI[0];
    heapN--;
    if (heapN > 0) {
      heapF[0] = heapF[heapN]; heapI[0] = heapI[heapN];
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1; let m = i;
        if (l < heapN && heapF[l] < heapF[m]) m = l;
        if (r < heapN && heapF[r] < heapF[m]) m = r;
        if (m === i) break;
        const tf = heapF[m]; heapF[m] = heapF[i]; heapF[i] = tf;
        const ti = heapI[m]; heapI[m] = heapI[i]; heapI[i] = ti;
        i = m;
      }
    }
    if (cur === gIdx) { result = buildPath(cur); break; }
    if (closedL[cur]) continue;
    closedL[cur] = 1;
    const cx = cur % WL, cy = Math.floor(cur / WL);
    {
      const dxh = cx > gx ? cx - gx : gx - cx, dyh = cy > gy ? cy - gy : gy - cy;
      const hh = kH * ((dxh > dyh ? dxh : dyh) + 0.4142 * (dxh < dyh ? dxh : dyh));
      if (hh < bestH) { bestH = hh; bestIdx = cur; }
    }
    const gCur = gL[cur];
    for (let di = 0; di < 8; di++) {
      const dx = DIRSX[di], dy = DIRSY[di];
      const nx = cx + dx, ny = cy + dy;
      if (nx < 0 || ny < 0 || nx >= WL || ny >= HL) continue;
      const nIdx = ny * WL + nx;
      if (passL[nIdx] !== 1) continue;
      if (unitBlock && nIdx !== gIdx && unitBlock.has(nIdx)) continue; // v44: friendly hulls block movement (sim unit collision) — route around them
      if (dx !== 0 && dy !== 0 && (passL[cy * WL + nx] !== 1 || passL[ny * WL + cx] !== 1)) continue; // corner rule
      if (closedL[nIdx]) continue;
      // v5 hull clearance: ban tiles too tight for this hull (start/goal exempt so a unit
      // already in a tight spot can still path out); penalise tight tiles + wedge memory
      const cdv = cdL[nIdx];
      if (minClearDist > 0 && nIdx !== gIdx && cdv < minClearDist) continue;
      let extra = cdv < 2.4 ? Math.round((2.4 - cdv) * 14) : 0;
      if (wedgeL[nIdx] > tickNow) extra += 900;
      const ng = gCur + Math.round((costL[nIdx] * DIRSC[di]) / 10) + extra;
      if (ng < gL[nIdx]) {
        if (gL[nIdx] === 0x3fffffff && closedL[nIdx] === 0) aTouched[aTouchedN++] = nIdx;
        gL[nIdx] = ng;
        cameL[nIdx] = cur;
        // push (inlined; same sift comparisons as v15)
        const dxh = nx > gx ? nx - gx : gx - nx, dyh = ny > gy ? ny - gy : gy - ny;
        let i = heapN++;
        heapF[i] = ng + kH * ((dxh > dyh ? dxh : dyh) + 0.4142 * (dxh < dyh ? dxh : dyh));
        heapI[i] = nIdx;
        while (i > 0) {
          const p = (i - 1) >> 1;
          if (heapF[p] <= heapF[i]) break;
          const tf = heapF[p]; heapF[p] = heapF[i]; heapF[i] = tf;
          const ti = heapI[p]; heapI[p] = heapI[i]; heapI[i] = ti;
          i = p;
        }
      }
    }
  }
  if (!result && bestIdx !== sIdx) result = buildPath(bestIdx); // partial path on cap
  lastAstarGuard = guard; tickExpansions46 += guard; // v21: pocket-death detection for the repath retry below
  return result; // v15: scratch reset deferred to next call's entry cleanup (interrupt-safe)
}

// ---------- line-of-fire checks ----------
function lineBlocked(ax, ay, bx, by) {
  // returns true if a direct shell would likely stop before reaching (bx,by):
  // ruin/building tiles block; >=4 forest tiles stop a shell (s3 exact ballistics).
  const d = dist(ax, ay, bx, by);
  if (d < FP) return false;
  const steps = Math.max(2, Math.ceil(d / (FP / 3)));
  let forestTiles = 0, lastForest = -1;
  const [stx, sty] = tileOf(ax, ay);
  const [ttx, tty] = tileOf(bx, by);
  const hA = heightAt(stx, sty), hB = heightAt(ttx, tty);
  for (let i = 1; i < steps; i++) {
    const t = i / steps;
    const x = ax + (bx - ax) * t, y = ay + (by - ay) * t;
    const tx = Math.floor(x / FP), ty = Math.floor(y / FP);
    if (!inMap(tx, ty)) return true;
    const cls = MAP.terrain[ty * W + tx];
    if (cls === 6 || cls === 8) return true; // ruin / building
    if (cls === 1) {
      const id = ty * W + tx;
      if (id !== lastForest) { forestTiles++; lastForest = id; if (forestTiles >= 4) return true; }
    }
    // rock / high ground: block if the tile rises well above the sight line
    const lineH = hA + (hB - hA) * t + 6;
    if (heightAt(tx, ty) > lineH + 14) return true;
  }
  return false;
}

// v45: entry-order lane check for fire decisions. friendlyInLane blocks
// on any friendly within 4t beyond the target; at point blank the shell
// enters the target circle (entry = d - targetRadius) long before a
// beyond-target hull (8cc8 g1: partner 1.4t past the target vetoed all
// fire for 3000t). Block only if the friendly's circle entry precedes
// the target's.
function friendlyLaneBlock45(u, tx, ty, friends, targetRadius, stall) {
  const d = dist(u.x, u.y, tx, ty);
  if (d < FP) return false;
  // beyond point blank the shell can miss the target and continue into a
  // beyond-target hull — keep the conservative lane rule there; also keep
  // it until a no-fire stall proves the conservative rule is freezing us
  if (d >= FP * 3.5 || (stall || 0) < 30) return friendlyInLane(u, tx, ty, friends);
  const ux = (tx - u.x) / d, uy = (ty - u.y) / d;
  const tr = targetRadius || FP / 2;
  const targetEntry = d - tr;
  for (const f of friends) {
    if (f.id === u.id || !f.alive) continue;
    const rx = f.x - u.x, ry = f.y - u.y;
    const proj = rx * ux + ry * uy;
    if (proj < FP * 0.5 || proj > d + FP * 4) continue;
    const perp = Math.abs(rx * uy - ry * ux);
    const fr = (R.units[f.kind].radius || FP / 2);
    if (perp >= fr + FP * 0.4) continue;
    const entry = proj - Math.sqrt(Math.max(0, fr * fr - perp * perp));
    if (entry < targetEntry - FP * 0.2) return true;
  }
  return false;
}

function friendlyInLane(u, tx, ty, friends) {
  const d = dist(u.x, u.y, tx, ty);
  if (d < FP) return false;
  const ux = (tx - u.x) / d, uy = (ty - u.y) / d;
  for (const f of friends) {
    if (f.id === u.id || !f.alive) continue;
    const rx = f.x - u.x, ry = f.y - u.y;
    const proj = rx * ux + ry * uy;
    if (proj < FP * 0.5 || proj > d + FP * 4) continue;
    const perp = Math.abs(rx * uy - ry * ux);
    const fr = (R.units[f.kind].radius || FP / 2);
    if (perp < fr + FP * 0.4) return true;
  }
  return false;
}

// ---------- controller ----------
globalThis.controller = {
  draft(h) {
    const d = h.draft;
    if (!d) return undefined;
    const fits = (p) => p.reduce((s, k) => s + (d.costs[k] ?? 99), 0) <= d.budget && p.every(k => d.roster.includes(k));
    if (fits(DRAFT_PICK)) return DRAFT_PICK;
    for (const alt of [["mbt", "artillery", "scout", "scout"], ["mbt", "mbt", "scout", "scout"], ["mbt", "apc", "scout", "scout"]]) {
      if (fits(alt)) return alt;
    }
    return undefined;
  },

  hello(h) {
    R = h.rules; MAP = h.map; SIDE = h.side;
    W = MAP.width; H = MAP.height;
    groundH = MAP.ground || MAP.heights;
    pass = new Uint8Array(W * H);
    cost = new Int32Array(W * H);
    for (let i = 0; i < W * H; i++) {
      const sp = R.terrainSpeed[MAP.terrain[i]] ?? 0;
      pass[i] = sp > 0 ? 1 : 0;
      cost[i] = sp > 0 ? Math.max(4, Math.round((10 * FP) / sp)) : 9999;
    }
    // v3: inflate cost next to impassable tiles so A* paths keep hull clearance at corners
    // (live/local replays showed the MBT wedged on building corners for thousands of ticks)
    for (let ty = 0; ty < H; ty++) for (let tx = 0; tx < W; tx++) {
      const i = ty * W + tx;
      if (!pass[i]) continue;
      let adj = 0;
      for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]]) {
        if (!passAt(tx + dx, ty + dy)) adj++;
      }
      if (adj) cost[i] += adj * 3;
    }
    // v5 hull clearance: chamfer distance transform — distance (tiles) from each tile
    // centre to the nearest impassable tile centre. A tile orthogonally adjacent to a
    // building has clearDist 1.0 → only 0.5 tiles of hull clearance, less than the MBT
    // radius 0.6, so tile-centre paths along walls wedge the hull (b584/bf139 replays).
    clearDist = new Float32Array(W * H);
    for (let i = 0; i < W * H; i++) clearDist[i] = pass[i] ? 1e6 : 0;
    for (let ty = 0; ty < H; ty++) for (let tx = 0; tx < W; tx++) {
      const i = ty * W + tx;
      if (!pass[i]) continue;
      let m = clearDist[i];
      if (tx > 0) m = Math.min(m, clearDist[i - 1] + 1);
      if (ty > 0) m = Math.min(m, clearDist[i - W] + 1);
      if (tx > 0 && ty > 0) m = Math.min(m, clearDist[i - W - 1] + 1.4142);
      if (tx < W - 1 && ty > 0) m = Math.min(m, clearDist[i - W + 1] + 1.4142);
      clearDist[i] = m;
    }
    for (let ty = H - 1; ty >= 0; ty--) for (let tx = W - 1; tx >= 0; tx--) {
      const i = ty * W + tx;
      if (!pass[i]) continue;
      let m = clearDist[i];
      if (tx < W - 1) m = Math.min(m, clearDist[i + 1] + 1);
      if (ty < H - 1) m = Math.min(m, clearDist[i + W] + 1);
      if (tx < W - 1 && ty < H - 1) m = Math.min(m, clearDist[i + W + 1] + 1.4142);
      if (tx > 0 && ty < H - 1) m = Math.min(m, clearDist[i + W - 1] + 1.4142);
      clearDist[i] = m;
    }
    wedgeUntil = new Map();
    wedgeArr = new Int32Array(W * H);
    aG = new Int32Array(W * H).fill(0x3fffffff);
    aCame = new Int32Array(W * H).fill(-1);
    aClosed = new Uint8Array(W * H);
    aHeapF = new Float64Array(W * H);
    aHeapI = new Int32Array(W * H);
    aTouched = new Int32Array(W * H);
    aTouchedN = 0;
    // cover tiles: forest, or passable tiles touching a building/ruin (lock-breaking shadow)
    coverTiles = [];
    for (let ty = 0; ty < H; ty++) for (let tx = 0; tx < W; tx++) {
      if (!passAt(tx, ty)) continue;
      const cls = MAP.terrain[ty * W + tx];
      let cov = cls === 1;
      if (!cov) {
        for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
          if (inMap(tx + dx, ty + dy)) { const c2 = MAP.terrain[(ty + dy) * W + tx + dx]; if (c2 === 6 || c2 === 8) { cov = true; break; } }
        }
      }
      if (cov) coverTiles.push([tx, ty]);
    }
    const sp = MAP.spawns[SIDE], esp = MAP.spawns[1 - SIDE];
    spawnPt = tileCentre(sp[0], sp[1]);
    enemySpawnPt = tileCentre(esp[0], esp[1]);
    centreOpens = (R.objectives && R.objectives.centreOpensAt) || 0;
    const cx = (W / 2) * FP, cy = (H / 2) * FP;
    objectives = (h.objectives || []).map((o, idx) => ({ x: o.x, y: o.y, radius: o.radius, weight: o.weight, idx, fireTiles: [] }));
    let bestC = Infinity;
    objectives.forEach((o, i) => { const d = dist(o.x, o.y, cx, cy); if (d < bestC) { bestC = d; centreIdx = i; } });
    const flanks = objectives.map((o, i) => i).filter(i => i !== centreIdx);
    flanks.sort((a, b) => dist(objectives[a].x, objectives[a].y, spawnPt[0], spawnPt[1]) - dist(objectives[b].x, objectives[b].y, spawnPt[0], spawnPt[1]));
    nearFlankIdx = flanks.length ? flanks[0] : -1;
    farFlankIdx = flanks.length > 1 ? flanks[1] : -1;
    // firing tiles per objective: passable ring tiles near the point, high ground first, own-side bias
    for (const o of objectives) {
      const [otx, oty] = tileOf(o.x, o.y);
      const cand = [];
      const rr = Math.ceil(o.radius / FP) + 5;
      for (let dy = -rr; dy <= rr; dy++) for (let dx = -rr; dx <= rr; dx++) {
        const tx = otx + dx, ty = oty + dy;
        if (!passAt(tx, ty)) continue;
        const dd = Math.hypot(dx, dy);
        if (dd < 1.5 || dd > rr) continue;
        const ownBias = -dist(tx * FP, ty * FP, spawnPt[0], spawnPt[1]) / FP * 0.15;
        cand.push({ tx, ty, s: heightAt(tx, ty) + ownBias - dd * 0.4 });
      }
      cand.sort((a, b) => b.s - a.s);
      o.fireTiles = cand.slice(0, 10).map(c => tileCentre(c.tx, c.ty));
      // spotter tiles: firing tiles with a clear line to the objective centre (keeps the
      // holder visible so artillery memory targets stay fresh)
      o.spotTiles = o.fireTiles.filter(t => !lineBlocked(t[0], t[1], o.x, o.y));
      if (!o.spotTiles.length) o.spotTiles = o.fireTiles.slice(0, 3);
      // own-side edge point INSIDE the radius (contest position) and staging point outside it
      const ea = angleTo(o.x, o.y, spawnPt[0], spawnPt[1]);
      const er = (ea / FULL) * 2 * Math.PI;
      o.edgePt = [o.x + Math.cos(er) * o.radius * 0.65, o.y + Math.sin(er) * o.radius * 0.65];
      o.stagePt = [o.x + Math.cos(er) * (o.radius + FP * 2.5), o.y + Math.sin(er) * (o.radius + FP * 2.5)];
      o.edgeAng = ea;
    }
    objHeldSince = objectives.map(() => -1);
    flankTasks = []; flankTaskFail = null; flankDeaths = {}; seenEnemyKinds34 = new Set(); flankLeakCum34 = {}; pairTgt48Id = null; pairTgt48Last = -999; flankFinishCache48 = null; flankFinishTick48 = -999; flankFinishCache48 = null; flankFinishTick48 = -999;
    memory = new Map(); seen41 = new Map(); hpHist42 = new Map();
    unitState = new Map();
    repathQueue = [];
  },

  tick(o) {
    try { return tickInner(o); } catch (e) {
      return { units: (o.units || []).filter(u => u.alive).map(u => ({ id: u.id, throttle: 0 })) };
    }
  },
};

function st(u) {
  let s = unitState.get(u.id);
  if (!s) { s = { path: null, pi: 0, goalTile: null, backoffUntil: 0, backoffSteer: FP, lastRepath: -999, piTrack: -1, piSince: 0, piX: 0, piY: 0, piTravel: 0, orbitCapUntil: 0, lsMode: "contest" }; unitState.set(u.id, s); }
  return s;
}

function pickEscape(u, goal, friends) {
  // nearest reachable point 5 tiles away, fanning around the goal direction. v5: the
  // escape segment must have hull clearance — v4 only checked tile passability of the
  // goal/midpoint, so it kept picking goals beyond the wall the hull was wedged on.
  const base = angleTo(u.x, u.y, goal[0], goal[1]);
  const minClear = (R.units[u.kind].radius || FP / 2) / FP + 0.6;
  let best = null, bestScore = -1;
  for (const off of [0, 450, -450, 900, -900, 1350, -1350, 1800, -1800]) {
    const a = (base + off) & (FULL - 1);
    const rad = (a / FULL) * 2 * Math.PI;
    const gx = u.x + Math.cos(rad) * FP * 5, gy = u.y + Math.sin(rad) * FP * 5;
    const [gtx, gty] = tileOf(gx, gy);
    if (!passAt(gtx, gty)) continue;
    let segMin = clearDist[gty * W + gtx];
    for (let k = 1; k <= 4; k++) {
      const px44 = u.x + (gx - u.x) * k / 5, py44 = u.y + (gy - u.y) * k / 5;
      const [tx, ty] = tileOf(px44, py44);
      if (!passAt(tx, ty)) { segMin = -1; break; }
      // v44: escape segments must also clear friendly hulls (sim unit
      // collision wedged the escape against the pocket scout)
      let unitHit44 = false;
      for (const f44 of friends || []) {
        if (!f44.alive || f44.id === u.id || (R.units[f44.kind] && R.units[f44.kind].air)) continue;
        const rr44 = ((R.units[u.kind].radius || FP / 2) + (R.units[f44.kind].radius || FP / 2)) / FP + 0.4;
        if (distT(px44, py44, f44.x, f44.y) < rr44) { unitHit44 = true; break; }
      }
      if (unitHit44) { segMin = -1; break; }
      segMin = Math.min(segMin, clearDist[ty * W + tx]);
    }
    if (segMin >= minClear) return [gx, gy];
    if (segMin > bestScore) { bestScore = segMin; best = [gx, gy]; }
  }
  return best;
}

function moveToward(u, goal, arriveR, order, opts) {
  // opts: {reverse:boolean, speedCap:0..1}
  const s = st(u);
  const d = dist(u.x, u.y, goal[0], goal[1]);
  // v21: nav-arrival aids apply only to flank-bound units in the arrival zone
  // (goal = flank objective centre, radius 5-6 + 16t approach) or when nav is
  // struggling (partials/escalation) — mid-map nav stays v20-exact so
  // centre/flank trades are unperturbed (hunter parity)
  const onFullPath = !!(s.path && s.goalTile && s.path.length && s.path[s.path.length - 1][0] === s.goalTile[0] && s.path[s.path.length - 1][1] === s.goalTile[1]);
  // v33 centre-arrival fix (41bc): centre-bound MBTs pre-open get the
  // v21 capture aids (abeam/closest-approach/centred capture) that
  // were flankNav-only — with the plain 0.8t tile-centre capture an
  // MBT (turning radius 3.4t) orbits path waypoints without ever
  // registering capture, crawling dC35->31 over 300t while a 3-MBT
  // rush parks inside the centre at t325. Scoped via opts.rush33
  // (MBT, homeOb=centre, pre-open) so centre/flank trades post-open
  // stay v32-exact.
  const rush33 = !!opts.rush33;
  // v38 (e714): rush38 = rush33 transit aids for far transit any family
  // (nature-map corridor crawl left MBTs dC47-49 at open vs enemy dC4-12).
  const rush38 = rush33 || !!opts.rush38;
  const flankNav = (!!s.flankNav && (d <= FP * 22 || s.navEscalate || (s.partialN || 0) >= 1 || onFullPath)) || rush38;
  if (d <= arriveR) { order.throttle = 0; s.stuckSince = tickNow; s.anchorX = u.x; s.anchorY = u.y; return true; }
  // v3 stuck-escape: if we have barely moved for ~2 s while trying to drive, break out
  // toward open ground and force a fresh path (wedged-hull loop fix)
  if (s.anchorX === undefined || dist(u.x, u.y, s.anchorX, s.anchorY) > FP * 1.2) {
    s.anchorX = u.x; s.anchorY = u.y; s.stuckSince = tickNow;
  }
  if (tickNow - (s.stuckSince || 0) > 45 && tickNow >= (s.escapeUntil || 0)) {
    const esc = pickEscape(u, goal, opts && opts.friends);
    if (esc) { s.escapeGoal = esc; s.escapeUntil = tickNow + 30; s.path = null; s.lastRepath = -999; } // G13: escape-keep off
    s.stuckSince = tickNow; s.anchorX = u.x; s.anchorY = u.y;
  }
  if (tickNow < (s.escapeUntil || 0) && s.escapeGoal) {
    const specE = R.units[u.kind];
    const ddE = angDiff(u.heading, angleTo(u.x, u.y, s.escapeGoal[0], s.escapeGoal[1]));
    order.steer = clamp(Math.round((ddE / specE.turnRate) * FP), -FP, FP);
    order.throttle = Math.abs(ddE) > 700 ? Math.round(FP * 0.3) : FP;
    return false;
  }
  const [gtx, gty] = tileOf(goal[0], goal[1]);
  // v21: a goal-tile change within arrival distance needs no repath — sweep goals
  // churned the queue every few ticks in fights and every queued repath could be
  // a 2200-3300 expansion tick (mochi g1: 58 dropped ticks, alternating busts)
  const goalChanged = !s.goalTile || Math.abs(s.goalTile[0] - gtx) + Math.abs(s.goalTile[1] - gty) > 3; // variant F
  const pathDone = !s.path || s.pi >= s.path.length;
  if ((goalChanged || pathDone || tickNow - s.lastRepath > 140) && !repathQueue.includes(u.id)) repathQueue.push(u.id);
  s.pendingGoal = [gtx, gty];
  // v6 progress guarantee: if distance-to-goal has not improved by 1.5 tiles in 200
  // ticks, navigation is looping (95c gap queue, a03 scout orbit) — escalate to a
  // stepping-stone goal (max-clearance tile toward the goal) and reopen local wedge
  // bans that may be sealing the only corridor. v7: faster window (130t), wider stone
  // ring, and a second failed cycle escalates to via-point routing through the nearest
  // objective's spot tiles (d6e g2: last scout wedged 450t on the flank->centre route
  // at a water/ruin boundary, centre never re-contested, eliminated while ahead).
  if (s.viaGoal) {
    if (dist(u.x, u.y, s.viaGoal[0], s.viaGoal[1]) < FP * 2) {
      // v8: a via that produced no net progress toward the real goal must not reset
      // the escalation — f99 g2's scout looped flank-spot<->ridge for 3000t because
      // arrival zeroed stepCycles every cycle. Keep the cycle count and escalate A*.
      if (s.viaD0 !== undefined && d > s.viaD0 - FP * 3) { s.navEscalate = 1; s.stepCycles = 1; s.path = null; s.lastRepath = -999; }
      else s.stepCycles = 0;
      s.viaGoal = null; s.progD = undefined;
    }
    else goal = s.viaGoal;
  }
  if (d > FP * 6) {
    // v21 (flankNav only): advancing along the current path IS progress — a wall
    // detour (mochi g2 F1: 43-tile path around the x54-60 wall) holds Euclidean
    // goal distance flat for 130t+, and the step-stone escalation kept discarding
    // the good path
    if (flankNav && s.path && s.pi > (s.progPi || 0)) { s.progPi = s.pi; s.progD = d; s.progT = tickNow; }
    if (s.path && s.pi < (s.progPi || 0)) s.progPi = s.pi;
    if (s.progD === undefined || d < s.progD - FP * 3) { s.progD = d; s.progT = tickNow; s.stepGoal = null; s.stepCycles = 0; }
    else if (tickNow - (s.progT || 0) > (flankNav ? 300 : 130) && tickNow >= (s.stepUntil || 0)) {
      s.progT = tickNow; s.progD = d;
      s.stepCycles = (s.stepCycles || 0) + 1;
      const [utx, uty] = tileOf(u.x, u.y);
      if (s.stepCycles >= 2) {
        wedgeClear();
        // v8: via candidates must make real progress toward the goal and must not
        // repeat the last via — v7 scored flank spot tiles (5t away, 0.5 weight on
        // goal distance) as the best via for a centre-bound scout, routing it back
        // to the flank it was leaving (f99 g2 loop). Stage points included: the
        // own-side approach corridor is the known-reachable route to an objective.
        const dGoalNow = distT(u.x, u.y, goal[0], goal[1]);
        let bestVia = null, bdVia = 1e9;
        const considerVia = (t) => {
          if (!t) return;
          if (s.lastVia && Math.abs(t[0] - s.lastVia[0]) < FP && Math.abs(t[1] - s.lastVia[1]) < FP) return;
          if (distT(t[0], t[1], goal[0], goal[1]) > dGoalNow - 4) return;
          const dd = distT(u.x, u.y, t[0], t[1]) + distT(t[0], t[1], goal[0], goal[1]);
          if (dd < bdVia) { bdVia = dd; bestVia = t; }
        };
        for (const o of objectives) { for (const t of (o.spotTiles || [])) considerVia(t); considerVia(o.stagePt); }
        if (bestVia && distT(u.x, u.y, bestVia[0], bestVia[1]) > 3) { s.viaGoal = bestVia; s.lastVia = bestVia; s.viaD0 = d; s.path = null; s.lastRepath = -999; goal = bestVia; }
        else s.navEscalate = 1; // no progress-making via: brute-force the detour with a bigger A* cap
        s.stepCycles = 0;
      } else {
        for (const [idx, until] of wedgeUntil) {
          const wx = idx % W, wy = Math.floor(idx / W);
          if (Math.abs(wx - utx) <= 8 && Math.abs(wy - uty) <= 8) wedgeDel(idx);
        }
        let bestS = null, bestSc = -1e9;
        const dGoalNow = distT(u.x, u.y, goal[0], goal[1]);
        for (let dy = -16; dy <= 16; dy++) for (let dx = -16; dx <= 16; dx++) {
          const tx = utx + dx, ty = uty + dy;
          if (!passAt(tx, ty)) continue;
          const dd = Math.hypot(dx, dy);
          if (dd < 3 || dd > 16) continue;
          const c = tileCentre(tx, ty);
          // v7: never step backward — cd05's primary oscillated 450 ticks because the
          // clearance term (2.2x) outweighed goal distance (0.35x) and picked open tiles
          // BEHIND the unit; require real forward progress toward the goal
          if (distT(c[0], c[1], goal[0], goal[1]) > dGoalNow - 1.5) continue;
          const sc = clearDist[ty * W + tx] * 2.2 - distT(c[0], c[1], goal[0], goal[1]) * 0.35 - dd * 0.15;
          if (sc > bestSc) { bestSc = sc; bestS = c; }
        }
        if (bestS) { s.stepGoal = bestS; s.stepUntil = tickNow + 160; s.path = null; s.lastRepath = -999; }
      }
    }
  } else { s.progD = undefined; s.stepGoal = null; s.stepCycles = 0; }
  if (s.stepGoal && tickNow < (s.stepUntil || 0)) {
    if (dist(u.x, u.y, s.stepGoal[0], s.stepGoal[1]) < FP * 1.2) { s.stepGoal = null; s.progD = undefined; }
    else goal = s.stepGoal;
  }
  // follow path if we have one for a nearby goal, else steer direct with obstacle fan
  let wp = goal;
  let tightNav = false;
  // v11 pi-stall breaker: pi unchanged >260t while the hull travelled >6t but
  // displaced <1.5t = orbiting a waypoint inside its turning circle (5bc g1:
  // scout#7 circled path[1] for ~3000t; repath churn kept resetting pi to 0/1).
  // Ban the orbited tile, skip it, cap speed so the next waypoint is capturable.
  // v21: turning radius per kind (MBT ~3.4t, scout ~1.9t) — waypoint capture and
  // stall tests scale by it (mochi g2: tasked MBT orbited (57,52) for 1000t+)
  const turnRad0 = (R.units[u.kind].turnRate || 100) / FULL * 2 * Math.PI;
  const turnR0 = ((R.units[u.kind].speed || FP / 5) / FP) / Math.max(turnRad0, 1e-6);
  if (s.path && s.pi < s.path.length) {
    if (s.pi !== s.piTrack) { s.piTrack = s.pi; s.piSince = tickNow; s.piX = u.x; s.piY = u.y; s.piTravel = 0; }
    s.piTravel = (s.piTravel || 0) + Math.abs(u.speed) / FP;
    if (tickNow - (s.piSince || 0) > 260 && (s.piTravel || 0) > 6 && dist(u.x, u.y, s.piX, s.piY) < FP * (flankNav ? Math.max(1.5, turnR0 * 2.2) : 1.5)) {
      wedgeSet(s.path[s.pi][1] * W + s.path[s.pi][0], tickNow + 400);
      s.pi++; s.piTrack = s.pi; s.piSince = tickNow; s.piX = u.x; s.piY = u.y; s.piTravel = 0;
      s.orbitCapUntil = tickNow + 60;
      s.stepCycles = Math.max(s.stepCycles || 0, 1); s.progT = tickNow;
      s.path = null; s.lastRepath = -999;
      if (!repathQueue.includes(u.id)) repathQueue.push(u.id);
    }
  }
  if (s.path && s.pi < s.path.length) {
    // v21: capture is measured to the centred steering point (below), not the
    // tile centre — in a 1-wide slot the hull aims 0.3t west of centre and the
    // 0.8t tile-centre capture never registered (mochi F2 slot (71,77))
    const hullR0 = (R.units[u.kind].radius || FP / 2) / FP;
    const centred0 = (tx, ty) => {
      const c = tileCentre(tx, ty);
      const gx = (clearDist[ty * W + Math.min(W - 1, tx + 1)] - clearDist[ty * W + Math.max(0, tx - 1)]);
      const gy = (clearDist[Math.min(H - 1, ty + 1) * W + tx] - clearDist[Math.max(0, ty - 1) * W + tx]);
      const m = Math.hypot(gx, gy);
      if (m < 0.05) return c;
      const sh = Math.min(0.45, m * 0.3) * FP / m;
      return [c[0] + gx * sh, c[1] + gy * sh];
    };
    while (s.pi < s.path.length) {
      const c = flankNav ? centred0(s.path[s.pi][0], s.path[s.pi][1]) : tileCentre(s.path[s.pi][0], s.path[s.pi][1]);
      const dWp = dist(u.x, u.y, c[0], c[1]);
      const wpClear = clearDist[s.path[s.pi][1] * W + s.path[s.pi][0]];
      const capR = flankNav && wpClear <= hullR0 + 0.55 ? FP * 1.6 : FP * 0.8;
      // v21 abeam capture: at an impassable corner the hull centre cannot close
      // within 0.8t of the corner waypoint's tile centre (water/ruin edge +
      // turning dynamics), so pi stalls while the hull orbits the corner for
      // hundreds of ticks (mochi F2: tasked scout held at 12.6t, pi=1 looping).
      // Advance when the waypoint is abeam (behind the line to the next
      // waypoint) and within 2.5t — the unit has effectively passed it.
      let abeam = false;
      const abeamR = flankNav ? FP * Math.max(2.5, Math.min(6, turnR0 * 1.3)) : 0;
      if (dWp < abeamR && s.pi + 1 < s.path.length) {
        const c2 = tileCentre(s.path[s.pi + 1][0], s.path[s.pi + 1][1]);
        abeam = (c[0] - u.x) * (c2[0] - u.x) + (c[1] - u.y) * (c2[1] - u.y) < 0;
      }
      // v21 closest-approach capture: an MBT orbits a waypoint at ~1t (turning
      // radius 3.4t at speed, capture radius 0.8t) without ever registering
      // capture or abeam (mochi g2: (56,52) orbited 1000t+). If the hull came
      // within abeamR and is now receding past its closest approach, it has
      // effectively passed the waypoint.
      if (s.wpTrackPi !== s.pi) { s.wpTrackPi = s.pi; s.wpMinD = dWp; }
      else if (dWp < s.wpMinD) s.wpMinD = dWp;
      const passedClosest = flankNav && s.wpMinD < abeamR && dWp > s.wpMinD + FP * 0.5;
      if (dWp < capR || abeam || passedClosest) { s.pi++; s.piTrack = s.pi; s.piSince = tickNow; s.piX = u.x; s.piY = u.y; s.piTravel = 0; s.wpTrackPi = -1; } else break;
    }
    if (s.pi < s.path.length) {
      // v6 centreline driving: shift the waypoint toward higher clearance so a 1.2-wide
      // hull threads 2-tile gaps on the centreline instead of clipping both walls from
      // tile centres (95c: gap free band y 63.6-64.4, tile centres at 63.5/64.5)
      const hullR = (R.units[u.kind].radius || FP / 2) / FP;
      const centred = (tx, ty) => {
        const c = tileCentre(tx, ty);
        const gx = (clearDist[ty * W + Math.min(W - 1, tx + 1)] - clearDist[ty * W + Math.max(0, tx - 1)]);
        const gy = (clearDist[Math.min(H - 1, ty + 1) * W + tx] - clearDist[Math.max(0, ty - 1) * W + tx]);
        const m = Math.hypot(gx, gy);
        if (m < 0.05) return c;
        const sh = Math.min(0.45, m * 0.3) * FP / m;
        return [c[0] + gx * sh, c[1] + gy * sh];
      };
      const curClear = clearDist[s.path[s.pi][1] * W + s.path[s.pi][0]];
      // v21: inclusive — 2-wide corridor tiles have clearDist exactly 1.0, which
      // the strict < excluded: hulls entered mochi's F2 corridor at full speed
      // with corner-cutting lookahead and wedged on the corner
      tightNav = flankNav ? curClear <= hullR + 0.55 : curClear < hullR + 0.55;
      // corner-cutting lookahead only where the corridor is wide enough for the hull —
      // and only if the cut segment itself clears impassable corners (3817468688: scout
      // wedged 3000t at a water corner, lookahead kept cutting across it into BLK)
      // hull-disc segment clearance: tile-BFS clearDist overestimates corner clearance
      // (2950288811: MBT wedged at a water corner — segment samples were passable but
      // the hull disc overlapped the impassable tile square by 0.4t)
      const segClear = (x0, y0, x1, y1) => {
        const d = dist(x0, y0, x1, y1);
        const steps = Math.max(2, Math.ceil(d / (FP * 0.5)));
        for (let k = 1; k <= steps; k++) {
          const px = x0 + (x1 - x0) * k / steps, py = y0 + (y1 - y0) * k / steps;
          const [tx, ty] = tileOf(px, py);
          for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
            const nx = tx + dx, ny = ty + dy;
            if (!inMap(nx, ny) || passAt(nx, ny)) continue;
            const cx = Math.max(nx * FP, Math.min(px, (nx + 1) * FP));
            const cy = Math.max(ny * FP, Math.min(py, (ny + 1) * FP));
            if (dist(px, py, cx, cy) < (hullR - 0.1) * FP) return false;
          }
        }
        return true;
      };
      let li = tightNav ? s.pi : Math.min(s.path.length - 1, s.pi + 2);
      if (li > s.pi && !segClear(u.x, u.y, ...centred(s.path[li][0], s.path[li][1]))) li = s.pi;
      wp = centred(s.path[li][0], s.path[li][1]);
      // pi waypoint keeps centreline shift; hull-disc check gates lookahead only
      if (dist(u.x, u.y, goal[0], goal[1]) < FP * 3) wp = goal;
    }
  }
  const spec = R.units[u.kind];
  let want = angleTo(u.x, u.y, wp[0], wp[1]);
  if (opts && opts.reverse) want = (want + FULL / 2) & (FULL - 1);
  const dd = angDiff(u.heading, want);
  order.steer = clamp(Math.round((dd / spec.turnRate) * FP), -FP, FP);
  let cap = (opts && opts.speedCap) || 1;
  if (tickNow < (s.orbitCapUntil || 0)) cap = Math.min(cap, 0.5); // v11: shrink turning radius after an orbit break
  if (tightNav) cap = Math.min(cap, 0.45); // thread tight gaps slowly, hull centred
  // v6 chokepoint separation: don't shove into a friendly hull just ahead (95c: all
  // four units queued and wedged each other at one 2-tile gap)
  for (const f of (opts && opts.friends) || []) {
    if (f.id === u.id || !f.alive) continue;
    const fd = dist(u.x, u.y, f.x, f.y);
    if (fd < FP * 2.0 && Math.abs(angDiff(u.heading, angleTo(u.x, u.y, f.x, f.y))) < 500) { cap = Math.min(cap, 0.3); break; }
  }
  // v33 rush33: drive through turns on the pre-open centre approach —
  // the 0.25/0.6 turn throttles halve average speed in waypoint-dense
  // corridors (41bc MBTs averaged ~0.09 t/tick vs the rush's 0.12);
  // abeam capture absorbs the wider turning radius.
  let thr = rush38
    ? (Math.abs(dd) > 700 ? Math.round(FP * 0.5) : Math.abs(dd) > 300 ? Math.round(FP * 0.85) : FP)
    : (Math.abs(dd) > 700 ? Math.round(FP * 0.25) : Math.abs(dd) > 300 ? Math.round(FP * 0.6) : FP);
  order.throttle = Math.round(thr * cap) * (opts && opts.reverse ? -1 : 1);
  if (u.blocked) {
    s.lastBlockedTick = tickNow;
    s.backoffUntil = tickNow + 10; s.backoffSteer = (u.id % 2 ? FP : -FP);
    // v5 wedge memory: ban the tile the hull is pressed against so the next A* routes
    // around this corridor instead of re-approaching the same wall (b584: 2800 ticks)
    const hrad = (u.heading / FULL) * 2 * Math.PI;
    const [btx, bty] = tileOf(u.x + Math.cos(hrad) * FP * 1.2, u.y + Math.sin(hrad) * FP * 1.2);
    if (inMap(btx, bty)) wedgeSet(bty * W + btx, tickNow + 350);
    // v10 wedge-breaker: repeated blocks against the same path waypoint mean the
    // hull cannot centre on that tile (corner clip BFS clearance overestimates);
    // ban the waypoint tile itself so the repath routes around the corner instead
    // of re-approaching it forever (14da g1: flank-task MBT looped 900t+).
    if (s.path && s.pi < s.path.length) {
      const wc = tileCentre(s.path[s.pi][0], s.path[s.pi][1]);
      if (dist(u.x, u.y, wc[0], wc[1]) < FP * 3) {
        const key = s.path[s.pi][1] * W + s.path[s.pi][0];
        if (s.wpKey === key) s.wpBlockN = (s.wpBlockN || 0) + 1; else { s.wpKey = key; s.wpBlockN = 1; }
        if (s.wpBlockN >= 3) { wedgeSet(key, tickNow + 900); s.wpBlockN = 0; if (flankNav) { s.pi++; s.piTrack = s.pi; s.piSince = tickNow; s.piX = u.x; s.piY = u.y; s.piTravel = 0; s.orbitCapUntil = tickNow + 60; } }
      }
    }
    // v21: flankNav units keep the path through single corner clips (mochi F2's
    // 45-tile corridor path was discarded on the first clip three times); other
    // units keep v20's discard-and-repath (centre trades unchanged)
    if (!flankNav) { s.path = null; s.lastRepath = -999; }
    if (tickNow - (s.blockWinStart || 0) > 140) { s.blockWinStart = tickNow; s.blockN = 0; }
    s.blockN = (s.blockN || 0) + 1;
    if (s.blockN >= 3) { s.stuckSince = tickNow - 100; } // repeated blocks: escape next tick
  }
  if (tickNow < s.backoffUntil) { order.throttle = -Math.round(FP * 0.7); order.steer = s.backoffSteer; }
  return false;
}

function doRepaths(unitsById) {
  // one A* per tick, round-robin, to stay inside the CPU budget
  if (!repathQueue.length) return;
  const id = repathQueue.shift();
  const u = unitsById.get(id);
  if (!u || !u.alive) return;
  const s = st(u);
  if (!s.pendingGoal) return;
  const [sx, sy] = tileOf(u.x, u.y);
  // v44: friendly hull tiles are movement-blocked in the sim (unit
  // collision) but A* ignored units — a scout parked on the route
  // wedged the hunting MBT for 250t (hunter 1788458060s0)
  // scoped to escalated repaths only: normal routing stays v43-exact
  // (always-on unit bans desynced the pair vs omega / flipped 3724842645)
  const unitBlock44 = null;
  for (const f44 of unitBlock44 ? unitsById.values() : []) {
    if (!f44.alive || f44.id === u.id || (R.units[f44.kind] && R.units[f44.kind].air)) continue;
    const [fx44, fy44] = tileOf(f44.x, f44.y);
    if (inMap(fx44, fy44)) unitBlock44.add(fy44 * W + fx44);
  }
  // v5: hull-clearance floor per kind (radius tiles + 0.6 ≈ clearance to tile edge 0.5
  // plus margin); if the clearance path ends far from the goal, fall back to an
  // unrestricted path when it gets closer (tight objective pockets still reachable)
  const minClear = (R.units[u.kind].radius || FP / 2) / FP + 0.6;
  // clearance path first; if it ends far from the goal (tight objective pocket), retry
  // unrestricted in the same tick and keep whichever ends closer. The retry costs ~1-2
  // interrupted ticks per match in smoke (budget 41/40) but measurably wins games
  // (house 294-26 vs 287-33 for a next-tick retry) — path quality beats the lost ticks.
  // v8: repeated partial paths (cap exhausted before reaching the goal) escalate the
  // next repath to a 3x cap — a detour around a barrier needs more expansions than
  // the steady-state budget, and re-running the same capped search just re-ends at
  // the same wall (f99 g2: scout partial-pathed into a ridge face for 3000t)
  const stickyEsc = !!(s.flankNav && s.stickyGoal && s.stickyGoal[0] === s.pendingGoal[0] && s.stickyGoal[1] === s.pendingGoal[1]);
  const escalated = s.navEscalate || stickyEsc;
  const capMul = escalated ? 3 : 1;
  const endDist = (path) => path && path.length ? Math.hypot(path[path.length - 1][0] - s.pendingGoal[0], path[path.length - 1][1] - s.pendingGoal[1]) : 1e9;
  // v6: intermediate clearance (hull+0.1) admits 2-tile gaps the full-clearance ban
  // rejects, while keeping tight-tile penalties so the path threads the gap instead
  // of hugging walls (95c: unrestricted retry wedged the hull at a 2-tile gap mouth)
  const midClear = (R.units[u.kind].radius || FP / 2) / FP + 0.1;
  let p = null;
  if (escalated) {
    // v15: escalated repath = ONE 3x search (v13 ran up to three 3x searches in one
    // tick — the smoke peak of 41/40 interrupt units). Alternate mid/min clearance on
    // successive escalated repaths: mid admits the tight detour corridors, min can
    // succeed where mid's wider frontier exhausts the cap first.
    p = astar(sx, sy, s.pendingGoal[0], s.pendingGoal[1], s.escMinNext ? minClear : midClear, capMul, unitBlock44);
    if (endDist(p) > 5) s.escMinNext = s.escMinNext ? 0 : 1; else s.escMinNext = 0;
    // v21: pocket-death retry for flank-bound units (heap empties <200 expansions
    // in a clearance pocket; retry the other clearance same tick)
    if (s.flankNav && endDist(p) > 5 && lastAstarGuard < 200) {
      const pAlt = astar(sx, sy, s.pendingGoal[0], s.pendingGoal[1], s.escMinNext ? minClear : midClear, capMul, unitBlock44);
      if (endDist(pAlt) < endDist(p)) p = pAlt;
      if (endDist(p) > 5) s.escMinNext = s.escMinNext ? 0 : 1; else s.escMinNext = 0;
    }
  } else {
    // v15: on city maps the full-clearance search almost always ends partial (2-wide
    // streets have clearDist 1 < minClear), so cap it at half — it still wins whenever
    // it can reach within 600 expansions; the mid search then runs at full cap.
    // Worst repath tick: 600+1200 expansions (v13: 1200+1200+1200).
    // v21 goal-entry precheck: the goal tile is clearance-exempt but its neighbours
    // are not — if no neighbour tile admits minClear (corner rule included), the
    // minClear search is provably doomed and burns a full 1100-expansion cap
    // before the mid search runs (mochi g1 trade phase: 2200-expansion ticks at
    // t379/425/609/655 = the live dropped ticks 371/401/427/470). Skip straight
    // to midClear; paths are unchanged whenever minClear could have succeeded.
    let goalEntry = Math.abs(sx - s.pendingGoal[0]) <= 1 && Math.abs(sy - s.pendingGoal[1]) <= 1;
    if (!goalEntry) {
      const gx2 = s.pendingGoal[0], gy2 = s.pendingGoal[1];
      for (let dy2 = -1; dy2 <= 1 && !goalEntry; dy2++) for (let dx2 = -1; dx2 <= 1; dx2++) {
        if (!dx2 && !dy2) continue;
        const nx2 = gx2 + dx2, ny2 = gy2 + dy2;
        if (nx2 < 0 || ny2 < 0 || nx2 >= W || ny2 >= H) continue;
        const nIdx2 = ny2 * W + nx2;
        if (pass[nIdx2] !== 1) continue;
        if (dx2 && dy2 && (pass[gy2 * W + nx2] !== 1 || pass[ny2 * W + gx2] !== 1)) continue;
        if (clearDist[nIdx2] >= minClear) { goalEntry = true; break; }
      }
    }
    // v49: goalEntry was computed but never wired — doomed minClear searches
    // burned a full 1100-expansion cap before midClear ran (exp=2202 ticks,
    // the live worst ticks). Skip straight to midClear when no neighbour
    // admits minClear; paths identical whenever minClear could succeed.
    p = goalEntry ? astar(sx, sy, s.pendingGoal[0], s.pendingGoal[1], minClear, MAP.family === "city" ? 0.5 : capMul, unitBlock44) : null;
    if (endDist(p) > 5 && tickExpansions46 <= 1400) {
      const pMid = astar(sx, sy, s.pendingGoal[0], s.pendingGoal[1], midClear, tickExpansions46 >= 1000 ? 0.6 : capMul, unitBlock44);
      if (endDist(pMid) < endDist(p)) p = pMid;
      // v15: unrestricted retry skipped when midClear <= 1.0 — passable tiles all have
      // clearDist >= 1 (chamfer min), so mid and unrestricted admit the identical tile
      // set and the third search deterministically returns the mid result (1508 t43:
      // the wasted third city search was part of the interrupting tick).
      if (endDist(p) > 5 && midClear > 1.0 && tickExpansions46 <= 1200) {
        const p2 = astar(sx, sy, s.pendingGoal[0], s.pendingGoal[1], 0, capMul, unitBlock44);
        if (endDist(p2) < endDist(p)) p = p2;
      }
    }
  }
  if (endDist(p) > 5) {
    s.partialN = (s.partialN || 0) + 1;
    if (s.partialN >= 2 && !s.navEscalate) {
      s.navEscalate = 1;
      // wedge bans may be sealing the detour corridor — reopen the local ones
      const [utx, uty] = tileOf(u.x, u.y);
      for (const [idx, until] of wedgeUntil) {
        const wx = idx % W, wy = Math.floor(idx / W);
        if (Math.abs(wx - utx) <= 10 && Math.abs(wy - uty) <= 10) wedgeDel(idx);
      }
    }
  } else { s.partialN = 0; s.navEscalate = 0; if (s.flankNav) s.stickyGoal = [s.pendingGoal[0], s.pendingGoal[1]]; }
  if (p) { s.path = p; s.pi = 0; s.goalTile = s.pendingGoal; s.lastRepath = tickNow; }
}

function threatOf(kind) {
  return { missile: 34, mbt: 30, artillery: 28, apc: 24, drone: 20, engineer: 16, scout: 14 }[kind] || 12;
}

function tickInner(o) {
  tickNow = o.tick; tickExpansions46 = 0;
  dt49 = lastTick49 === null ? 1 : Math.min(4, Math.max(1, tickNow - lastTick49)); lastTick49 = tickNow;
  if (!o.canMove) return { units: [] }; // startup window: orders would be refused
  const friends = o.units.filter(u => u.alive);
  const byId = new Map(o.units.map(u => [u.id, u]));
  // memory update
  for (const c of o.contacts) { memory.set(c.id, { ...c, last: tickNow }); seen41.set(c.id, { ...c, last: tickNow }); }
  // v44 perf: draft accounting once per tick (was recomputed with array
  // spreads per MBT/scout per tick)
  let _drones44 = 0, _armour44 = 0, _missile44 = false;
  for (const m of seen41.values()) { if (m.kind === "drone") _drones44++; else if (m.kind === "mbt" || m.kind === "apc") _armour44++; else if (m.kind === "missile") _missile44 = true; }
  const draftOk44 = seen41.size >= 4 || (_drones44 >= 2 && _armour44 === 0) || (tickNow - strongSig44Tick < 700 && _armour44 >= 2 && _drones44 === 0) || (_missile44 && _armour44 >= 2);
  for (const [id, m] of seen41) if (tickNow - m.last > 1500) seen41.delete(id);
  // v26 B2: missile memories retained 1200t (parked-missile hunt target);
  // other kinds keep the 500t prune.
  for (const [id, m] of memory) if (tickNow - m.last > (m.kind === "missile" ? 1200 : 500)) memory.delete(id);
  doRepaths(byId);
  // v27 blind-fire detection: missile-scale one-tick hp loss on friendly
  // armour with no live missile contact and no recent artillery warning.
  // A drone must be in the picture: drone-spotted fire is the blind
  // mechanism, and the drone gate keeps mirror trades (two MBT shells or
  // a rear hit landing the same tick, 41-82hp) and engineer mines (45)
  // from false-triggering search/relief vs brawler/holder drafts.
  {
    const liveMissile = o.contacts.some(c => c.kind === "missile");
    const droneSeen = o.contacts.some(c => c.kind === "drone") || [...memory.values()].some(m => m.kind === "drone" && tickNow - m.last < 300);
    // v42 window-drop: missile volleys land as 40-70hp hits spread over
    // a few ticks (a359 mbt#6 160->60 across t500-600 with no single
    // >=80 tick, and each impact refreshed lastShellTick, vetoing the
    // one-tick read). Armour losing >=60hp within 100t with a drone
    // in the picture, no live missile contact and no live armour
    // contact within 26t is drone-spotted missile fire.
    const armourNear42 = o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && o.units.some(f => f.alive && (f.kind === "mbt" || f.kind === "apc") && distT(f.x, f.y, c.x, c.y) <= 26));
    for (const u of o.units) {
      const cur = u.alive ? u.hp : 0;
      const prev = prevFriendHp.get(u.id);
      if (u.kind === "mbt" || u.kind === "apc") {
        let hist = hpHist42.get(u.id);
        if (!hist) { hist = []; hpHist42.set(u.id, hist); }
        hist.push(cur);
        if (hist.length > 121) hist.shift();
        // v43: LOS-pocket fire (5054 g1: no drones in draft, hulls
        // took 100hp/125t with zero contacts) arms the same read —
        // the armourNear42 guard already excludes visible trades.
        // v43b: without a drone, require no armour memory near the
        // victim either — LOS flicker in a mirror trade otherwise
        // false-arms blind responses vs an unseen MBT shooter
        // (starter 56502658: hp7 hull drove into centre on
        // blindFar42 and died; v42 never armed).
        const armourMemNear43 = [...memory.values()].some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 150 && distT(u.x, u.y, m.x, m.y) <= 30);
        if (!liveMissile && !armourNear42 && hist.length > 20) {
          const winDrop = Math.max(...hist) - cur;
          if (winDrop >= (droneSeen ? 60 : 50) && (droneSeen || !armourMemNear43)) blindFire = { tick: tickNow, id: u.id, x: u.x, y: u.y };
        }
      }
      if (prev !== undefined && (u.kind === "mbt" || u.kind === "apc")) {
        const drop = prev - cur;
        if (!liveMissile && ((droneSeen && drop >= 40 && tickNow - lastShellTick > 120) || (drop >= 80 && !armourNear42 && ![...memory.values()].some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 150 && distT(u.x, u.y, m.x, m.y) <= 30)))) blindFire = { tick: tickNow, id: u.id, x: u.x, y: u.y };
      }
      // v44: screened-missile signature (77bb: missile parked 30-44t behind
      // 2 centre MBTs, zero contacts all game; v43's armour-memory guard
      // attributed every missile hit to the armour trade and blindFire
      // never armed). A one-tick drop >=42 exceeds any single MBT shell
      // (max rear 41); armour-only needs two shells landing the same tick.
      // Arm on: single >=42 with <=1 armour memory near the victim, two
      // >=42 team drops within 600t (missile reload 200t cadence), or a
      // >=42 drop inside a >=90/120t window on the same hull.
      if (prev !== undefined && (u.kind === "mbt" || u.kind === "apc") && !liveMissile) {
        const drop44 = prev - cur;
        if (drop44 >= 42) {
          // aspect-aware attribution: expected max armour damage = sum of
          // aspect shells (front 25 / side 35 / rear 41) from armour
          // memories in gun range with LOS to the victim. A drop beyond
          // that cannot be armour-only (starter 3576916120: two shells
          // same tick = 76 falsely armed the missile signature and the
          // primary staged out of a winning trade).
          let exp44 = 0, armourNearN44 = 0;
          for (const m of memory.values()) {
            if ((m.kind !== "mbt" && m.kind !== "apc") || tickNow - m.last >= 150 || distT(u.x, u.y, m.x, m.y) > 34) continue;
            armourNearN44++;
            if (distT(u.x, u.y, m.x, m.y) > 31 || lineBlocked(m.x, m.y, u.x, u.y)) continue;
            const rel44 = Math.abs(((angleTo(m.x, m.y, u.x, u.y) - u.angle + FULL * 1.5) % FULL) - FULL / 2);
            exp44 += rel44 < FULL / 8 ? 41 : rel44 > FULL * 3 / 8 ? 25 : 35;
          }
          const sig44 = drop44 > exp44 + 2;
          if (sig44) {
            bigDrops44.push({ tick: tickNow, id: u.id });
            // v47: record the shooter bearing cone from hit aspect.
            // Missile raw 70 vs own armour gives exact aspect drops
            // (MBT 50/60/66, APC 58/62/66); facing arcs are front
            // +-60deg, rear 180+-60deg, side 60-120deg off hull
            // heading. Drone-gated (drone-spotted fire is the blind
            // mechanism; keeps artillery-splash coincidences out).
            if (droneSeen) {
              const arm47 = u.kind === "mbt" ? [20, 10, 4] : [12, 8, 4];
              let asp47 = -1, best47 = 99;
              for (let i47 = 0; i47 < 3; i47++) { const dd47 = Math.abs(drop44 - (70 - arm47[i47])); if (dd47 < best47) { best47 = dd47; asp47 = i47; } }
              if (best47 <= 3) {
                const h47 = u.angle / FULL * Math.PI * 2;
                blindHit47 = { tick: tickNow, id: u.id, x: u.x, y: u.y, centers: asp47 === 0 ? [h47] : asp47 === 2 ? [h47 + Math.PI] : [h47 + Math.PI / 2, h47 - Math.PI / 2], half: asp47 === 1 ? Math.PI / 6 : Math.PI / 3 };
              }
            }
            bigDrops44 = bigDrops44.filter(d => tickNow - d.tick <= 600);
          }
          const hist44 = hpHist42.get(u.id) || [];
          const win44 = hist44.length > 20 ? Math.max(...hist44) - cur : 0;
          if ((sig44 && bigDrops44.length >= 2) || (sig44 && armourNearN44 === 0)) {
            blindFire = { tick: tickNow, id: u.id, x: u.x, y: u.y };
            strongSig44Tick = tickNow;
          }
        }
      }
      prevFriendHp.set(u.id, cur);
    }
  }

  const myScore = o.score[SIDE], enScore = o.score[1 - SIDE];
  const lead = myScore - enScore;
  const sumW = objectives.reduce((s, x) => s + x.weight, 0) || 1;
  const remaining = Math.max(0, R.maxTicks - tickNow);
  const swing = remaining * sumW;
  const defensive = tickNow > 3000 && lead > swing * 0.55;
  const desperate = tickNow > 2600 && lead < -swing * 0.45;

  const mbts = friends.filter(u => u.kind === "mbt");
  const arty = friends.find(u => u.kind === "artillery");
  const apc = friends.find(u => u.kind === "apc");
  const scouts = friends.filter(u => u.kind === "scout");
  const mbt = mbts[0] || null;

  // squad focus target (live contacts); finish weakened armour first (v4: the 1v2 trade
  // in g1/g2 spread damage and killed nobody — concentrate on the weaker armour)
  let focus = null, focusScore = -1e9;
  for (const c of o.contacts) {
    let sc = threatOf(c.kind) + (1 - c.hpFrac / FP) * 55;
    if ((c.kind === "mbt" || c.kind === "apc" || c.kind === "missile") && c.hpFrac < FP * 0.55) sc += 34;
    if (mbt) {
      const d = distT(mbt.x, mbt.y, c.x, c.y);
      if (d <= 30) sc += 12;
      sc -= d * 0.25;
    }
    for (const ob of objectives) if (dist(c.x, c.y, ob.x, ob.y) <= ob.radius + FP) sc += 16;
    if (sc > focusScore) { focusScore = sc; focus = c; }
  }
  // v44 dead-memory inference: a ground memory not seen for >60t
  // while a friendly hull sits within 6t with a clear shell lane
  // would be in contact (sensor >=20, <4 forest tiles at 6t keeps
  // effective range >12) — it is dead. Drop it instead of orbiting
  // the corpse point (hunter 3337565728: sole hp15 hull chased the
  // dead MBT's memory for 250t, reload idle, missile lock rebuilt).
  for (const m44 of [...memory.values()]) {
    if (R.units[m44.kind] && R.units[m44.kind].air) continue;
    if (o.contacts.some(c => c.id === m44.id)) continue;
    // v45: widened (3257 g2 missed the 3t/100t window by 0.6t/14t and the
    // corpse memory ran both MBTs for 220t): <=5hp unseen >30t with a hull
    // within 10t LOS-clear is dead; <=0.25 unseen >50t within 7t is dead.
    const hp45d = (m44.hpFrac / FP) * ((R.units[m44.kind] && R.units[m44.kind].hp) || 100);
    // v45b: the <=0.25 tier at 50t/7t deleted a LIVE hp39 MBT (starter
    // 1401181143s0: memory dropped at age59, hull chased a stale 16.7t
    // memory while the hp39 tank killed it). Corpse tier (<=5hp) stays
    // fast; the 0.25 tier needs 150t unseen at <=4t LOS-clear.
    const near45 = friends.some(f => f.alive && !(R.units[f.kind] && R.units[f.kind].air) && distT(f.x, f.y, m44.x, m44.y) <= (hp45d <= 5 ? 10 : 4) && losClear44(f.x, f.y, m44.x, m44.y, (R.units[f.kind] && R.units[f.kind].sensor) || 20));
    if (near45 && ((hp45d <= 5 && tickNow - m44.last > 30) || (m44.hpFrac <= FP * 0.25 && tickNow - m44.last > 150))) memory.delete(m44.id);
  }
  // memory targets near objectives (parked holders) for artillery
  const memList = [...memory.values()];
  for (const m of memList) seenEnemyKinds34.add(m.kind);
  if (o.incoming && o.incoming.length) { lastShellTick = tickNow; lastShellImpact = [o.incoming[0].x, o.incoming[0].y]; }

  // anti-hunter threat picture: fresh missile carrier + spotter drone in memory
  let missileMem = null, droneMem = null;
  for (const m of memList) {
    if (m.kind === "missile" && tickNow - m.last < 240 && (!missileMem || m.last > missileMem.last)) missileMem = m;
    if (m.kind === "drone" && tickNow - m.last < 240 && (!droneMem || m.last > droneMem.last)) droneMem = m;
  }
  const missileThreat = !!missileMem, droneThreat = !!droneMem;

  const objState = o.objectives || [];
  const centre = centreIdx >= 0 ? objectives[centreIdx] : null;
  const centreState = centreIdx >= 0 ? objState[centreIdx] : null;
  const centreOpen = tickNow >= centreOpens;
  const enemyNear = (ob, extra) => memList.some(m => tickNow - m.last < 160 && dist(m.x, m.y, ob.x, ob.y) <= ob.radius + extra);
  const enemyArmorNear = (ob, extra) => memList.some(m => tickNow - m.last < 160 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, ob.x, ob.y) <= ob.radius + extra);
  const armorCountNear = (ob, extra) => memList.filter(m => tickNow - m.last < 160 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, ob.x, ob.y) <= ob.radius + extra).length;
  const centreEnemyHeld = centreState && centreState.owner === 1 - SIDE && centreState.state === "held";
  if (centreEnemyHeld) { if (centreHeldSince < 0) centreHeldSince = tickNow; } else centreHeldSince = -1;
  if (centreState && centreState.owner === SIDE && centreState.state === "held") { if (usHeldCentreSince < 0) usHeldCentreSince = tickNow; } else usHeldCentreSince = -1;
  if (centre && o.contacts.some(c => dist(c.x, c.y, centre.x, centre.y) <= centre.radius + FP * 8)) lastCentreContact = tickNow;

  // --- leak accounting: an objective the enemy sole-holds scores weight*mult every tick.
  // Any friendly unit inside the radius contests it and stops the bleeding, so leaks get a
  // designated contester immediately — v2 let a parked MBT score 4/tick for thousands of ticks.
  const usIn = (ob) => friends.some(u => dist(u.x, u.y, ob.x, ob.y) <= ob.radius);
  const leaks = objectives.map((ob, i) => {
    const stt = objState[i];
    const held = stt && stt.owner === 1 - SIDE && stt.state === "held";
    if (held) { if (objHeldSince[i] < 0) objHeldSince[i] = tickNow; } else objHeldSince[i] = -1;
    const scoringOpen = i !== centreIdx || centreOpen;
    const enemyIn = memList.some(m => tickNow - m.last < 200 && dist(m.x, m.y, ob.x, ob.y) <= ob.radius);
    const mult = memList.some(m => m.kind === "apc" && tickNow - m.last < 200 && dist(m.x, m.y, ob.x, ob.y) <= ob.radius + FP * 2) ? 2 : 1;
    const rate = scoringOpen && (held || (enemyIn && !usIn(ob))) ? ob.weight * mult : 0;
    return { idx: i, ob, held, rate, since: objHeldSince[i] };
  }).filter(l => l.rate > 0).sort((a, b) => b.rate - a.rate);
  const centreLeak = leaks.find(l => l.idx === centreIdx) || null;
  const flankLeak = leaks.find(l => l.idx !== centreIdx) || null;
  const centreSiege = centre && centreOpen && (centreEnemyHeld || enemyArmorNear(centre, FP * 5));

  // --- v4 duty assignment: persistent by unit id, transfers only on death. (v3 hardcoded
  // scoutB=centre / scoutA=flank by array index; when scoutB died the centre leak had no
  // contester for 2000+ ticks in g1. Nearest-unit assignment flips duties as units move,
  // so v4 pins duties to ids: centre duty inherits to the flank scout on death.)
  const nearFlank = nearFlankIdx >= 0 ? objectives[nearFlankIdx] : null;
  const farFlank = farFlankIdx >= 0 ? objectives[farFlankIdx] : null;
  const byIdAsc = (list) => [...list].sort((a, b) => a.id - b.id);
  if (!dutyIds) {
    const ss = byIdAsc(scouts), ms = byIdAsc(mbts);
    dutyIds = {
      centre: apc ? apc.id : (ss.length ? ss[ss.length - 1].id : -1),
      flank: ss.length ? ss[0].id : -1,
      mbtP: ms.length ? ms[0].id : -1,
      mbtS: ms.length > 1 ? ms[1].id : -1,
    };
    if (dutyIds.centre === dutyIds.flank) dutyIds.flank = -1;
  }
  const aliveById = (id) => friends.find(u => u.id === id) || null;
  // death transfers: centre duty inherits to flank scout; primary MBT inherits to secondary
  if (dutyIds.centre >= 0 && !aliveById(dutyIds.centre)) {
    dutyIds.centre = dutyIds.flank >= 0 && aliveById(dutyIds.flank) ? dutyIds.flank : -1;
    if (dutyIds.centre === dutyIds.flank) dutyIds.flank = -1;
  }
  if (dutyIds.mbtP >= 0 && !aliveById(dutyIds.mbtP)) { dutyIds.mbtP = dutyIds.mbtS; dutyIds.mbtS = -1; }
  // v44: cripple role swap — a primary ground to <35% hp cannot stage,
  // cover a hunt, or hold the trade, and the healthy secondary's search
  // role gated on primary-inside/staging deadlocked 4732 (primary parked
  // at hp15 for 1600t, missile never searched, centre lost on score).
  // Swap roles while the secondary is materially healthier; stable
  // because the condition clears once the healthy hull is primary.
  { const p44 = aliveById(dutyIds.mbtP), s44 = aliveById(dutyIds.mbtS);
    if (p44 && s44 && p44.hp / p44.maxHp < 0.35 && s44.hp / s44.maxHp > p44.hp / p44.maxHp + 0.3 && (tickNow - strongSig44Tick < 900 || (missileMem && tickNow - missileMem.last < 900))) { dutyIds.mbtP = s44.id; dutyIds.mbtS = p44.id; } }
  const centreDuty = dutyIds.centre >= 0 ? aliveById(dutyIds.centre) : null;
  const flankDuty = dutyIds.flank >= 0 ? aliveById(dutyIds.flank) : null;
  const mbtPrimary = dutyIds.mbtP >= 0 ? aliveById(dutyIds.mbtP) : mbt;
  const mbtSecondary = dutyIds.mbtS >= 0 ? aliveById(dutyIds.mbtS) : null;
  const dutyOf = (u) => u === centreDuty ? "centre" : u === flankDuty ? "flank" : "support";
  const usInCentre = centre ? friends.some(u => dist(u.x, u.y, centre.x, centre.y) <= centre.radius) : false;
  // v30b: v30's parked-pair / drone-at-centre / mbt-far checks are
  // computed ONCE here with squared distances. v30 evaluated them
  // per unit per tick (memList filters + hypot), which pushed live
  // QuickJS ticks over the 40-unit budget (~22% dropped ticks in
  // public set m_9adc6b536273 vs ~0% for v29).
  let parkedPair30 = false, droneCentre30 = false, mbtFar30 = false;
  if (centre) {
    const rPark = centre.radius + FP * 4, rPark2 = rPark * rPark;
    const rDrone = centre.radius + FP * 10, rDrone2 = rDrone * rDrone;
    let parkedN = 0, parkedMissile = false;
    for (let i = 0; i < memList.length; i++) {
      const m = memList[i];
      const dx = m.x - centre.x, dy = m.y - centre.y, d2 = dx * dx + dy * dy;
      if ((m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 200 && m.speed < 2500 && d2 <= rPark2) { parkedN++; if (m.kind === "missile") parkedMissile = true; }
      if (m.kind === "drone" && m.hpFrac > 0 && tickNow - m.last < 60 && d2 <= rDrone2) droneCentre30 = true;
    }
    parkedPair30 = parkedN >= 2 && parkedMissile;
    if (mbts.length > 0) { mbtFar30 = true; for (let i = 0; i < mbts.length; i++) { const dx = mbts[i].x - centre.x, dy = mbts[i].y - centre.y; if (dx * dx + dy * dy <= (FP * 26) * (FP * 26)) { mbtFar30 = false; break; } } }
  }
  const enemyArmourInCentre = centre ? armorCountNear(centre, 0) : 0;
  const enemyArmourNearCentre = centre ? armorCountNear(centre, FP * 8) : 0;
  const mbtSupportNearCentre = mbts.some(u => centre && distT(u.x, u.y, centre.x, centre.y) <= 22);
  const fArmourNearCentre = centre ? friends.filter(u => (u.kind === "mbt" || u.kind === "apc" || u.kind === "missile") && distT(u.x, u.y, centre.x, centre.y) <= 30).length : 0;
  // v7 entry sync: per-MBT support picture. Support = the other MBT can actually join
  // the centre fight soon: already inside, ETA to its edge point <=70t, or within 26t
  // with a clear firing lane to centre. cd05's primary sat 17-26t from the fight for
  // 300+ ticks but LoF-blocked by the chokepoint forest — distance alone lied.
  const edgePtApprox = (u) => {
    if (!centre) return null;
    const off = u === mbtPrimary ? 0 : 0.55;
    const a = centre.edgeAng + Math.round(off * FULL / (2 * Math.PI));
    const rad = (a / FULL) * 2 * Math.PI;
    return [centre.x + Math.cos(rad) * centre.radius * 0.65, centre.y + Math.sin(rad) * centre.radius * 0.65];
  };
  const etaToEdge = (u) => {
    if (!centre) return 0;
    if (dist(u.x, u.y, centre.x, centre.y) <= centre.radius + FP) return 0;
    const ep = edgePtApprox(u);
    const dEdge = distT(u.x, u.y, ep[0], ep[1]);
    let eta = dEdge / 0.16;
    const s = unitState.get(u.id);
    if (s && s.path && s.pi < s.path.length && s.goalTile && Math.hypot(s.goalTile[0] * FP - centre.x, s.goalTile[1] * FP - centre.y) < FP * 22) {
      eta = Math.max(eta, (s.path.length - s.pi) * 1.15 / 0.16); // detours count
    }
    // honest ETA from observed closing rate: path-length/0.16 assumes full speed, but
    // forest/rough crawls run at 0.04t/tick (3428989595: ETA read ~95, actual arrival
    // 250t — partner committed on the lie and died solo). Rate applies only while far
    // out; a staged unit (dEdge<=6) can still move at full speed on commit.
    if (s) {
      if (s.rateT === undefined || tickNow - s.rateT >= 50) {
        if (s.rateD !== undefined) s.rate = Math.min(0.2, Math.max(0.02, (s.rateD - dEdge) / Math.max(1, tickNow - s.rateT)));
        s.rateD = dEdge; s.rateT = tickNow;
      }
      if (s.rate && dEdge > 6) eta = Math.max(eta, dEdge / s.rate);
    }
    // a unit whose current goal is far from centre (missile hunt, flank) is not
    // "70t from supporting" — radial ETA lies (lantern side0: primary committed on a
    // hunting secondary's radial ETA and died solo before t800)
    if (s && s.goalTile && Math.hypot(s.goalTile[0] * FP - centre.x, s.goalTile[1] * FP - centre.y) > FP * 22) eta = Math.max(eta, 160);
    return Math.min(400, eta);
  };
  // v34 cap-threat signature, computed once per tick (single memList pass):
  // 2+ enemy MBTs inside centre, a missile parked near centre, or a
  // drone-spotted anchor (fresh drone near centre + enemy MBT in band).
  // These are the pictures where waiting donates ticks/locks and the eta
  // cap below must release regroup; holder/brawler pictures (1 MBT + APC,
  // or 2 MBTs still outside) keep the honest ETA. Parked-hull memory trust
  // (1200t) so the signature does not flicker off mid-trade.
  let capThreat34 = false;
  if (centre) {
    let mbtInC34 = 0, mbtBand34 = 0, missileAnchor34 = false;
    for (let i = 0; i < memList.length; i++) {
      const m = memList[i];
      if (tickNow - m.last >= 200 && !(m.speed < 2500 && tickNow - m.last < 1200)) continue;
      const d = dist(m.x, m.y, centre.x, centre.y);
      if (m.kind === "mbt") { if (d <= centre.radius + FP) mbtInC34++; if (d <= centre.radius + FP * 16) mbtBand34++; }
      else if (m.kind === "missile" && d <= centre.radius + FP * 24) missileAnchor34 = true;
    }
    const droneAnchor34 = !!(droneMem && tickNow - droneMem.last < 240 && dist(droneMem.x, droneMem.y, centre.x, centre.y) <= centre.radius + FP * 24);
    capThreat34 = mbtInC34 >= 2 || missileAnchor34 || (droneAnchor34 && mbtBand34 >= 1);
  }
  const mbtSupport = new Map();
  for (const u of mbts) {
    const other = mbts.find(x => x.id !== u.id) || null;
    if (!other) { mbtSupport.set(u.id, { ready: true, eta: 0, otherAlive: false }); continue; }
    const eta = etaToEdge(other);
    const otherInside = centre && dist(other.x, other.y, centre.x, centre.y) <= centre.radius + FP;
    const laneClear = centre && !lineBlocked(other.x, other.y, centre.x, centre.y);
    // paired advance: MBTs within 16t of each other support each other wherever they
    // are — path-ETA to the edge can read >90 in a terrain pocket while the pair
    // stands 3t apart, which made regroup/commit oscillate and never commit
    // (2654435761: pair parked at dC12-20 for 3000 ticks, lost 78-6822)
    const pairDist = distT(other.x, other.y, u.x, u.y);
    const paired = pairDist <= 16;
    // v8: a crippled partner (hp<40) outside the radius is not support that will join
    // the trade — counting it as alive/paired made the healthy MBT hold the band
    // waiting for a rallying wreck (f99 g2 family). Treat it as no support coming:
    // commit/drive-in logic then applies as if it were dead. Inside the radius it
    // still counts (it is contesting).
    const otherCrippled = other.hp < 40 && !otherInside;
    // v8: bare pairing no longer caps ETA at 40 — a partner 15t out on the same
    // bearing still needs its full entry time, and the cap committed the entrant
    // into a 140t solo window vs two guns (1936384585). Pairing counts only with
    // a clear firing lane, and ETA stays honest.
    const ready = otherInside || (!otherCrippled && (eta <= 70 || (pairDist <= 26 && laneClear)));
    // v34 (203f): eta pins at the 400 cap while both MBTs regroup-reverse in
    // the band — closing rate ~0 makes etaToEdge read 400 both ways, regroup
    // (eta>150) and commitBlocked (eta>100) sustain each other, and the pair
    // stalls at dC19-21 for 150t+ while parked enemy MBTs score. A partner
    // already in the centre band within 20t IS support inside ~140t; cap eta
    // there so regroup releases and the paired-entry break can fire. The cap
    // stays above syncEta (100) so the commit gate still syncs the entry —
    // this is not the v8 eta-40 solo-window cap (1936384585).
    const otherInBand34 = centre && dist(other.x, other.y, centre.x, centre.y) <= centre.radius + FP * 16;
    // Narrowed after starter-gate regression (1936384585 s0 flipped): the cap
    // applies only in the mutual-stall signature — the partner is ALSO in a
    // sync wait (its commitWaitSince is running). A partner merely arriving
    // through the band keeps its honest ETA (the v8 solo-window lesson).
    const otherWaitSince34 = unitState.get(other.id)?.commitWaitSince || 0;
    // capThreat34 (computed once above): narrowed after house-gate
    // regressions — the ungated cap flipped holder 3576916120 and brawler
    // 2084311110 (productive band-edge staging pushed into a losing pocket
    // trade), while gating on 2+ MBTs inside alone flipped hunter seeds
    // (the cap is what releases regroup so the pair kills the missile
    // instead of donating locks; 2323661502's cap window even predates the
    // first missile sighting, visible only through its drone spotter).
    // No wait-age floor: hunter 2323661502 stayed lost with age>60 — during
    // the t400-700 trade the sync wait flickers (eta crosses 100 as the
    // partner closes), so the age rarely exceeds 60 while the regroup
    // release is needed. capThreat34 is the scope; the wait just has to be
    // running.
    const otherWaiting34 = otherWaitSince34 > 0 && capThreat34;
    const eta34 = (!otherCrippled && otherInBand34 && pairDist <= 20 && otherWaiting34) ? Math.min(eta, 140) : eta;
    mbtSupport.set(u.id, { ready, eta: eta34, otherAlive: !otherCrippled });
  }
  const centreDutyInside = !!(centreDuty && centre && dist(centreDuty.x, centreDuty.y, centre.x, centre.y) <= centre.radius);
  // score-freeze breaker: if our score has not moved for >240 ticks, force occupation
  if (myScore !== lastScoreVal) { lastScoreVal = myScore; lastScoreTick = tickNow; }
  const scoreFrozen = tickNow - lastScoreTick > 240 && tickNow > 300;
  if (nearFlank && armorCountNear(nearFlank, FP * 10) === 0) { if (flankQuietSince < 0) flankQuietSince = tickNow; } else flankQuietSince = -1;
  const flankQuiet = flankQuietSince >= 0 && tickNow - flankQuietSince > 60;
  const centrePush = centreOpen && (!usInCentre || !!centreLeak || scoreFrozen);
  // v7 handover: centre open, nobody of ours inside, and the centre is contested,
  // leaking, or our score is frozen — the nearest backup commits NOW, no escort wait
  // (f030 g1: centre scout died ~t720, backup scout never entered, score froze at 924
  // while the solo MBT lost the 1v2 grind; same family in d6e g2, e845 g2, cd05)
  const centreVacant = centreOpen && !usInCentre && centreState && centreState.state === "empty";
  const handover = centreOpen && !usInCentre && (!!centreLeak || scoreFrozen);
  // v8: how long the centre has been bleeding uncontested — a duty scout that is
  // en route but stuck (nav) must not be the only contester forever (f99 g2)
  if (centreOpen && !usInCentre && centreLeak) { if (centreEmptySince < 0) centreEmptySince = tickNow; } else centreEmptySince = -1;
  const centreEmptyDur = centreEmptySince >= 0 ? tickNow - centreEmptySince : 0;
  const artyMemShared = memList.filter(m => m.kind === "artillery" && tickNow - m.last < 600)
    .sort((a, b) => (a.x - centre.x) ** 2 + (a.y - centre.y) ** 2 - ((b.x - centre.x) ** 2 + (b.y - centre.y) ** 2))[0] || null;
  // v5: wide-window enemy armour near centre (memory <320t, radius+14) — the secondary
  // MBT's "centre secure" test must not read enemy armour parked at dC21 as absence
  const wideEnemyArmourNearCentre = centre ? memList.filter(m => tickNow - m.last < 320 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 14).length : 0;
  // v9 flank-contest task: an enemy APC sole-holding a flank scores weight*2 every
  // tick (APC mult) — the same rate as centre — while every v8 duty stayed
  // centre-bound (flankLeak was computed but never assigned, and the flank holder
  // itself kept centreSecure false via the wide window, trapping the secondary).
  // Three cup sets lost 0-2 hill_locked with the holder uncontested 4000+ ticks,
  // incl. ~3500t at 3v1 (m_3cc0b4efff59, m_849966d10f96, m_95c5128487f8). Dispatch
  // ONE unit to contest/kill the holder once the leak is sustained and centre is
  // safe; the assignment is sticky until the holder is gone or centre emergencies.
  const centreEmergency = centreOpen && !usInCentre && (!!centreLeak || scoreFrozen);
  const enemyAliveEst = new Set(memList.filter(m => tickNow - m.last < 300 && m.hpFrac > 0).map(m => m.id)).size;
  const unitAdv = friends.length - enemyAliveEst;
  const insideCentre = (u) => centre && dist(u.x, u.y, centre.x, centre.y) <= centre.radius;
  // enemy armour closing on centre, excluding a unit parked inside a flank radius
  // (the holder itself sits ~30t out and must not veto its own contest)
  const armourClosingCentre = centre ? memList.some(m => tickNow - m.last < 160 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 16 && objectives.every((ob, i) => i === centreIdx || dist(m.x, m.y, ob.x, ob.y) > ob.radius)) : false;
  const centreSafeForFlank = centreOpen && !centreEmergency && enemyArmourInCentre === 0 && !armourClosingCentre && (usInCentre || (centreState && centreState.owner === SIDE));
  const sustainedFlanks = [];
  // v26 relief trade-risk: sustained at dur60 while enemy armour holds centre
  // and our centre armour does not outnumber it (relief dispatch only; the
  // safe gate needs eAC==0 and emerg needs centre empty, so neither widens).
  // Band-engaged armour counts: an MBT at the band (radius+16) is in the
  // trade even outside the radius (497 g1: primary at dC14 read as absent,
  // tradeRisk blocked the secondary's relief dispatch).
  const reliefTradeRisk = enemyArmourInCentre >= 1 && friends.filter(f => f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16).length <= enemyArmourInCentre;
  // v34: cumulative sole-hold ticks per flank (slow decay while not held) —
  // a roaming MBT holder (203f #6) steps out of the radius for 100-300t
  // stretches, resetting the continuous dur below every dispatch threshold
  // while still banking 543 leak ticks. The arm34 trigger reads cum>=200
  // with a short current hold.
  for (const l of leaks) {
    if (l.idx === centreIdx) continue;
    flankLeakCum34[l.idx] = l.held ? (flankLeakCum34[l.idx] || 0) + 1 : Math.max(0, (flankLeakCum34[l.idx] || 0) - 0.25);
  }
  for (const l of leaks) {
    if (l.idx === centreIdx || !l.held) continue;
    const dur = l.since >= 0 ? tickNow - l.since : 0;
    const need = unitAdv >= 2 || reliefTradeRisk ? 60 : tickNow > 3000 ? 90 : 150;
    if (dur >= need || ((flankLeakCum34[l.idx] || 0) >= 200 && dur >= 30)) sustainedFlanks.push({ idx: l.idx, ob: l.ob, rate: l.rate, dur });
  }
  sustainedFlanks.sort((a, b) => b.rate - a.rate || b.dur - a.dur);
  // v22 endgame preservation (cb54 g1, v21 cup debut): ahead 4v1 with net score
  // rate +3/tick (centre w4 vs flank w1), v21 fed MBT(0.71) -> scout -> scout ->
  // last MBT(0.41) solo into a parked MBT holder and was eliminated while ahead
  // 7137-2095; hill-lock was ~1100t away if the centre holder simply stayed. The
  // flank contest is worth its elimination risk only when the trade is favourable
  // or the score race demands it. raceAhead = we outscore them AND lead: then a
  // solo contest must be a finishing move (holder nearly dead) or a favourable
  // MBT trade, else send a pair or ride the centre score. Behind / losing the
  // race keeps v21 behaviour (3cc deficit case: contest or freeze forever).
  const ourRate = objectives.reduce((s, ob, i) => s + ((objState[i] && objState[i].owner === SIDE && objState[i].state === "held") ? ob.weight : 0), 0);
  const enRate = leaks.reduce((s, l) => s + l.rate, 0);
  const netRate = ourRate - enRate;
  const raceAhead = netRate > 0 && lead > 0;
  // a leaking sustained flank implies a live holder even when its memory entry
  // expired (cb54 t2341: holder unseen 299t -> enemyAliveEst 0 -> adv read 1 and
  // the solo-MBT clause dispatched our last unit). Dispatch advantage counts it.
  const advForDispatch = friends.length - Math.max(enemyAliveEst, sustainedFlanks.length);
  // v23 armour-mass gate (1bad 3-MBT draft): v22 reasoned about ONE holder; a
  // 3-MBT mass split us three ways (flank scout died on approach, secondary MBT
  // tasked on a stale/empty holder read then caught alone in the return lane,
  // centre left 2v3). Armour mass near a flank (400t memory — a mass does not
  // teleport) blocks solo AND pair dispatch: 2v3 in the open still loses, and
  // the mass must eventually come to centre where we fight together.
  const flankArmourN = (ob) => memList.filter(m => tickNow - m.last < 400 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, ob.x, ob.y) <= ob.radius + FP * 16).length;
  const flankArmourHp = (ob) => memList.filter(m => tickNow - m.last < 400 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, ob.x, ob.y) <= ob.radius + FP * 16).reduce((s, m) => s + m.hpFrac / FP, 0);
  const holderOf = (ob) => {
    let best = null;
    for (const m of memList) {
      if (tickNow - m.last >= 500 || dist(m.x, m.y, ob.x, ob.y) > ob.radius + FP * 8) continue;
      if (!best || m.hpFrac > best.hpFrac) best = m;
    }
    return best;
  };
  const holderIsArmour = (h) => !!h && (h.kind === "mbt" || h.kind === "apc" || h.kind === "missile");
  // unknown holder on a leaking flank: assume full-strength armour for gating
  const holderHpOf = (h) => h ? h.hpFrac / FP : 1;
  const soloOkV22 = (u, wf) => {
    if (!raceAhead) return true;
    const h = holderOf(wf.ob);
    if (h && !holderIsArmour(h)) return true; // scout/arty holder: contest freely
    const hHp = holderHpOf(h);
    const dm = flankDeaths[wf.idx];
    const lethalRecent = !!dm && tickNow - dm.tick < 900;
    if (u.kind === "scout") return hHp <= 0.25 && !lethalRecent;
    if (u.kind === "mbt" || u.kind === "apc") return u.hp / u.maxHp >= hHp + (lethalRecent ? 0.15 : 0.05) || hHp <= 0.3;
    return true;
  };
  flankTasks = flankTasks.filter(t => {
    const tu = aliveById(t.unitId);
    const tob = objectives[t.idx];
    // v26: holderAlive counts ANY holder kind — armour-only read cancelled
    // the task the tick our scout contested a scout-held flank (stillLeaking
    // goes false under contest, holderAlive false for a scout holder), so
    // the contester left, the flank re-leaked, and relief cycled (83ba g1:
    // arrive t1325, cancel t1350, re-dispatch t1525, cancel t1825).
    const holderAlive = tob && memList.some(m => tickNow - m.last < 240 && dist(m.x, m.y, tob.x, tob.y) <= tob.radius + FP * 4);
    const stillLeaking = leaks.some(l => l.idx === t.idx);
    const arrived = tu && tob && dist(tu.x, tu.y, tob.x, tob.y) <= tob.radius;
    if (arrived) t.arrivedAt = t.arrivedAt || tickNow;
    // v21 arrival escalation: a tasked unit struggling within radius+7 for 150t+
    // is wedged on the flank approach (mochi g1 scout at 17.5t, g2 nav-fail
    // cancel at 11.9t). Pause the nav-fail deadline while near (arrival struggle
    // is not nav failure), reopen wedge bans sealing the approach, and force an
    // escalated repath so A* re-threads the corner instead of cycling step/via
    // recoveries past the deadline.
    if (!arrived && tu && tob) {
      const dTask = dist(tu.x, tu.y, tob.x, tob.y);
      if (dTask <= tob.radius + FP * 12) {
        t.nearSince = t.nearSince || tickNow;
        t.deadline = (t.deadline || t.since + 700) + 1;
        if (tickNow - t.nearSince > 120 && (!t.arrEscAt || tickNow - t.arrEscAt > 300)) {
          t.arrEscAt = tickNow;
          const [otx, oty] = tileOf(tob.x, tob.y);
          for (const [idx, until] of wedgeUntil) {
            const wx = idx % W, wy = Math.floor(idx / W);
            if (Math.abs(wx - otx) <= 9 && Math.abs(wy - oty) <= 9) wedgeDel(idx);
          }
          const s2 = st(tu);
          // force the midClear escalated search: minClear dies in the cdv<1.05
          // pocket west of mochi F2 (heap empties, 2-tile path); midClear x3
          // threads the 2-wide southern corridor (probe: len 45 vs len 2)
          s2.navEscalate = 1; s2.escMinNext = 0; s2.path = null; s2.lastRepath = -999; s2.stepGoal = null; s2.viaGoal = null;
          if (!repathQueue.includes(tu.id)) repathQueue.push(tu.id);
        }
      } else t.nearSince = 0;
    }
    // v10: a sole MBT's own departure empties the centre (owner -> null), which
    // used to cancel its flank task the tick it left the radius — dispatch/return
    // oscillation, flank never contested (292a g2 injection t3662/t4026). Cancel
    // an MBT task only on a real centre threat. A scout task survives a centre
    // emergency that has already persisted 300t+ (centre contest is staffed or
    // wedged; the flank bleed is the bigger loss by then).
    const mbtCentreThreat = centreEmergency || enemyArmourInCentre > 0 || armourClosingCentre;
    if (!tu) {
      // v22: a tasked unit died at this flank — if an armour holder is still
      // there, mark the flank lethal so the next solo dispatch is gated harder
      // (cb54: scout feeds at t1442/t1855 followed the MBT death at t1373).
      const h = tob ? holderOf(tob) : null;
      if (holderIsArmour(h)) flankDeaths[t.idx] = { tick: tickNow, hpFrac: holderHpOf(h) };
      return false;
    }
    // v26: a relief task converts to a flank HOLD while we trail on score —
    // cancelling on holder death left the flank empty (empty scores 0) and
    // both scouts denied centre at 0-0 while the banked deficit froze
    // (83ba g1: F1 ours t2000-2100, scout left, 422-1726 frozen to hill lock).
    if (!holderAlive && !stillLeaking && !(t.relief && lead < 0)) return false;
    // v45 task swap: tasked MBT wedged 150t+ (partner hull + terrain pinch
    // on its route) while the partner MBT sits >=8t closer to the flank —
    // hand the task to the partner instead of cancelling the contest
    // (dec8 g2: secondary oscillated 350t against the primary's hull).
    if (tu && tu.kind === "mbt" && tob && t.bestDT45 && tickNow - t.bestDT45 > 150 && !t.arrivedAt) {
      const swap45 = friends.find(f => f.id !== tu.id && f.kind === "mbt" && f.alive && f.hp / f.maxHp >= 0.3 && !flankTasks.some(x => x.unitId === f.id) && dist(f.x, f.y, tob.x, tob.y) < dist(tu.x, tu.y, tob.x, tob.y) - FP * 2);
      if (swap45) { t.unitId = swap45.id; t.since = tickNow; t.bestD45 = null; t.bestDT45 = tickNow; t.swapped45 = true; t.deadline = tickNow + 400 + Math.round(dist(swap45.x, swap45.y, tob.x, tob.y) / FP) * 12; const ss45 = st(tu); ss45.flankVia45 = null; ss45.flankBest45 = null; }
    }
    // v23 mass recall: 2+ armour massing at the tasked flank outmatches a solo
    // task (scout always; MBT when the mass hp beats the task's combined hp) —
    // recall to centre instead of feeding the lane (1bad mbt#2/mbt#5).
    if (tob && flankArmourN(tob) >= 2) {
      const partner = t.partnerId != null ? aliveById(t.partnerId) : null;
      const taskHp = (tu.hp / tu.maxHp) + (partner ? partner.hp / partner.maxHp : 0);
      if (tu.kind === "scout" && !partner) return false;
      if (flankArmourHp(tob) > taskHp * (t.partnerId != null ? 1.35 : 1.15)) return false;
    }
    // v32: a scout32 contest (vs scout/unknown holder, no armour memory at
    // the flank) hands back to the armour paths the moment armour shows at
    // the flank or the centre emergencies — the scout's job was only to
    // stop a soft holder's bleed while the centre trade was won.
    if (t.scout32 && tob && (centreEmergency || flankArmourN(tob) >= 1 || holderIsArmour(holderOf(tob)))) return false;
    // v40: an apc40 scout contest hands back on centre emergency, an
    // MBT taking over the flank, or an armour mass forming there.
    if (t.apc40 && tob && (centreEmergency || flankArmourN(tob) >= 2 || (holderOf(tob) && holderOf(tob).kind === "mbt"))) return false;
    // v22: pair survivor — partner dead/gone, solo rules apply again; recall
    // rather than feed the second unit into a holder that outmatches it.
    if (t.partnerId != null && !aliveById(t.partnerId) && raceAhead) {
      const h = tob ? holderOf(tob) : null;
      if ((holderIsArmour(h) || !h) && !soloOkV22(tu, { idx: t.idx, ob: tob })) return false;
    }
    // v12 last-stand centre preemption: with <=2 units left, the enemy owning
    // centre and nobody inside it, an MBT flank task starves the w4 bleed for the
    // whole game (m_b966 g2: sole MBT held a flank#2 task for 2846t; the
    // centre-threat cancel below is memory-based and the centre holder sat beyond
    // sensor range, but objective ownership is always observed).
    if (tu.kind === "mbt" && friends.length <= 2 && centreState && centreState.owner === 1 - SIDE && !usInCentre) return false;
    // non-sole MBT tasks keep v9's strict cancel (3cc: secondary lingering on the
    // flank while the centre scout died alone flipped a won injection); only a
    // sole-dispatch MBT may ride out the empty-centre it created itself.
    // v29: a flank-relief MBT (dispatched with the centre trade already
    // won: no enemy armour inside, partner MBT holding centre) survives
    // the !centreSafeForFlank cancel while those conditions hold —
    // fb68 g1's flank scout sole-held 4560t because every dispatch
    // window required a live centre-duty scout or a fully safe centre.
    // Enemy armour re-entering centre still recalls it (mbtCentreThreat
    // with enemyArmourInCentre>0 breaks relief29Holds).
    // v33: band (radius+4) not radius — the centre partner's orbit
    // flickers across the radius boundary (dC5-7 vs r6) and each
    // flicker cancelled the pair MBT's task mid-approach (9adc g1).
    const relief29Holds = !!(t.relief29 && enemyArmourInCentre === 0 && friends.some(f => f.id !== tu.id && f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 2));
    // v34: an arm34 contest (single-armour flank holder, dispatched at centre
    // armour 2v1) survives while the centre balance left behind stays >= even
    // and no centre emergency — mbtCentreThreat (eAC>0) is the normal state
    // here, not a recall reason; the balance flip is.
    const arm34Holds = !!(t.arm34 && !centreEmergency && friends.filter(f => f.id !== tu.id && f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16).length >= enemyArmourInCentre);
    // v45 swap hold: the swapped-in hull rides out centre-safety flickers
    // while its partner covers the centre band and no enemy armour is in
    // centre (dec8 g2: swapped primary recalled at 82,62 by the vacant-
    // centre flicker before reaching the APC).
    const swapHolds45 = !!(t.swapped45 && friends.filter(f => f.id !== tu.id && f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16).length >= enemyArmourInCentre);
    if (tu.kind === "mbt" && mbtCentreThreat && !(t.soleDispatch && !centreEmergency && enemyArmourInCentre === 0 && !armourClosingCentre) && !relief29Holds && !arm34Holds && !swapHolds45) return false;
    if (tu.kind === "mbt" && !mbtCentreThreat && !centreSafeForFlank && !t.soleDispatch && !relief29Holds && !arm34Holds && !swapHolds45) return false;
    // v26: relief tasks survive centreEmergency flickers while the centre
    // duty scout is alive — the flicker is the duty scout's edge-hug sweep
    // stepping out of the radius for a few ticks (83ba g1: cancel/re-dispatch
    // cycles every ~250t kept the relief scout orbiting dF1 10-17 and the
    // contest never sustained). If the duty scout dies, the cancel applies.
    if (tu.kind !== "mbt" && centreEmergency && centreEmptyDur < 300 && !(t.relief && centreDuty)) return false;
    // v13: a vacant centre (nobody inside, no leak) must recall scout flank tasks
    // at once — v12 waited for scoreFrozen (240t) while the w4 centre scored 0
    // and both w1 flanks scored for the enemy (m_36135186545f g1: two vacant
    // runs of 427t/472t, ~3600 foregone centre points, lost by 905).
    // B3-only variant: scout vacant-cancel removed
    // v33: a pair task's deadline extends while its partner is alive
    // and closing on the flank (<=36t) — the scout sync-waits at
    // radius+10 and the MBT drives under pair31Sync; expiring the
    // deadline mid-approach blacklisted both in turn (9adc g1).
    if (t.partnerId != null && tob) { const p33 = aliveById(t.partnerId); if (p33 && dist(p33.x, p33.y, tob.x, tob.y) <= FP * 36) t.deadline = Math.max(t.deadline || 0, tickNow + 200); }
    // v45: progress-extended deadline — a tasked unit still closing on the
    // flank (incl. corridor reroutes whose straight-line distance closes
    // slowly) is not nav-failed (dec8 g2: secondary pocketed en route to
    // the APC flank, deadline cancelled the contest, APC scored free).
    if (tu && tob && tickNow < t.since + 2400) { const dd45 = dist(tu.x, tu.y, tob.x, tob.y); if (t.bestD45 == null || dd45 < t.bestD45 - FP * 2) { t.bestD45 = dd45; t.bestDT45 = tickNow; t.deadline = Math.max(t.deadline || 0, tickNow + 300); } }
    if (!t.arrivedAt && tickNow > (t.deadline || t.since + 700) && tob && dist(tu.x, tu.y, tob.x, tob.y) > tob.radius + FP * (tu.kind === "scout" ? 3 : 6)) {
      // nav-fail: blacklist this unit for this flank and let another candidate
      // take over next tick. Deadlines scale with assignment distance —
      // cross-map rotations legitimately take >700t (8499 flank2). A near-rim
      // retry stage was tested and measured worse (3cc g1 flipped to a loss),
      // so reassignment is the recovery path.
      flankTaskFail = { unitId: t.unitId, idx: t.idx, until: tickNow + 400 }; return false;
    }
    return true;
  });
  // up to two concurrent flank tasks when ahead on units (8499: both flanks held
  // by APCs at 4v2 — one contester still loses the rate race 4v(4+4))
  // v13 centre floor: concurrent flank tasks must leave at least one unit
  // untasked to staff the centre — with 2 units left and stale enemy memory
  // (unitAdv reads 2), v12 tasked BOTH (scout F2 + soleDispatch MBT F1) and
  // the w4 centre sat vacant for the scout's whole return drive
  // (m_36135186545f g1 injection: vacant 3027-3220). 4v2 double-flank
  // contesting (8499) is unaffected: friends-1 >= 2 there.
  const maxFlankTasks = Math.min(advForDispatch >= 2 ? 2 : 1, Math.max(1, friends.length - 1));
  // v10: when the centre emergency has persisted 300t+ with a sustained flank
  // leak, dispatch a scout to the flank anyway — centre-first starved the flank
  // for entire games when the centre contest was wedged/lost (292a g2: flank#1
  // sole-held 3627t under a permanent centreEmergency veto).
  // ...but only while an MBT is actually staffing the centre contest (within
  // 22t): otherwise the scout is the centre contester and sending it to the
  // flank empties the centre for good (3cc injection flipped on exactly this).
  const emergFlankDispatch = !centreSafeForFlank && centreEmergency && centreEmptyDur >= 300 && mbtSupportNearCentre;
  // v26 flank relief valve (83ba g1: centre contested all game — usIn=1 via the
  // duty scout, eAC=2, closing=1 — so centreSafeForFlank never opened and
  // centreEmergency never fired; the flank scout sole-held 1010t while our
  // flankDuty scout sat idle and the game was lost 254-2156). When the centre
  // is contested-safe (our contester inside, centre not leaking) and a flank
  // leak has been sustained 150t+ with no safe window, dispatch a scout (not
  // the centreDuty, not armour) to contest the flank holder. The centre
  // armour trade is untouched; the task auto-cancels if the centre contester
  // dies (centreEmergency + emptyDur<300 cancel below).
  // v26: relief fires at dur>=60 when the centre armour trade is at risk
  // (83ba g1: dur150 dispatch at t885 arrived after MBT#2 died ~t850; the
  // 1v2 focus then killed MBT#1 by t1250 despite centre support).
  const reliefDur = reliefTradeRisk ? 60 : 150;
  // v26: relief also fires pre-open (497 g1: F2 sole-held from t207, centre
  // opens t500 — waiting for centre gates gifted ~300t of leak). Pre-open
  // there is no centre trade to protect; staging MBTs hold the band.
  const reliefFlankDispatch = !centreSafeForFlank && !emergFlankDispatch && usInCentre && !centreLeak && centreDutyInside && sustainedFlanks.some(f => f.dur >= reliefDur);
  // v29 flank-relief MBT rotation (fb68 g1 residual): centre trade won
  // (no enemy armour inside, our MBT holding centre) but a parked scout
  // sole-holds a flank for thousands of ticks. When both MBTs live, the
  // partner holds centre at viable hp, and a soft holder has leaked
  // 300t+, the secondary MBT rotates out to kill/contest it.
  const mbtRelief29 = !centreSafeForFlank && !emergFlankDispatch && !reliefFlankDispatch && enemyArmourInCentre === 0 && usInCentre && mbtPrimary && mbtSecondary && sustainedFlanks.some(f => f.dur >= 300);
  // v32 scout-holder window (da79: enemy scout sole-held w2 F1 from ~t427;
  // relief needs the duty scout inside, r29 needs dur>=300 and a KNOWN soft
  // holder — the parked scout was never in memory (holderOf null read as
  // full armour), pair31 needs an armour pair, and centreSafe stayed shut
  // while enemy armour closed on centre). When we sole-hold centre (inside,
  // no enemy armour in radius, no emergency) and a flank has leaked 150t+
  // with zero armour memory at it, a scout/APC contest is cheap and safe:
  // entering the radius stops the bleed, and the scout32 recall above
  // hands the flank back if armour appears.
  const susArmN32 = sustainedFlanks.map(f => flankArmourN(f.ob));
  const scout32Dispatch = !centreSafeForFlank && !emergFlankDispatch && usInCentre && enemyArmourInCentre === 0 && !centreEmergency && friends.length >= 3 && sustainedFlanks.some((f, i) => f.dur >= 150 && susArmN32[i] === 0);
  // v34 (203f g1): a lone MBT sole-held flank#1 for 543t with NO contest path —
  // scout32 needs zero armour memory + sole-held centre, pair31 needs an
  // armour pair, mbtRelief29 needs a soft holder. When our centre-band armour
  // strictly outnumbers the enemy armour inside centre (203f t800-1100: 2v1),
  // one MBT can rotate to contest the single-armour holder 1v1 while centre
  // stays >= even. The arm34Holds recall below hands it back the moment the
  // centre balance flips.
  const usArmBand34 = friends.filter(f => f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16).length;
  // v34: count flank armour with parked-holder memory trust (1200t, as pair31)
  // — the 400t count reads 0 once a parked MBT holder leaves sensor range,
  // which shut the arm34 window and let scout32 send a scout at an MBT.
  const parkedArmCache34 = new Map();
  const parkedArmN34 = (ob) => { let v = parkedArmCache34.get(ob); if (v === undefined) { v = memList.filter(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, ob.x, ob.y) <= ob.radius + FP * 16 && (tickNow - m.last < 400 || (m.speed < 2500 && tickNow - m.last < 1200))).length; parkedArmCache34.set(ob, v); } return v; };
  // v34 (203f): the flank MBT holder was never sighted at all (parked beyond
  // sensor range from t317) — memory counts read 0 forever. But a leaking
  // flank has a holder by definition (objective ownership is observed), and
  // if every enemy kind ever sighted is armour (203f draft is 3xMBT), an
  // unknown holder is armour, not a scout. da79 keeps its scout32 path: its
  // drone was sighted early, so soft kinds are in the seen set.
  const armourOnlySeen34 = seenEnemyKinds34.size > 0 && ![...seenEnemyKinds34].some(k => k === "scout" || k === "drone" || k === "apc" || k === "artillery");
  const arm34Eligible34 = (ob) => parkedArmN34(ob) === 1 || (parkedArmN34(ob) === 0 && armourOnlySeen34 && !holderOf(ob));
  const arm34Trigger34 = (f) => f.dur >= 150 || ((flankLeakCum34[f.idx] || 0) >= 200 && f.dur >= 30);
  const arm34Dispatch = !centreSafeForFlank && !emergFlankDispatch && usInCentre && !centreEmergency && advForDispatch >= 0 && usArmBand34 > enemyArmourInCentre && sustainedFlanks.some(f => arm34Trigger34(f) && arm34Eligible34(f.ob));
  // v40 (dec876 g1): a lone APC sole-held flank#1 for 1333t (w2 = 2666
  // score) while the centre trade sat 2v2 — arm34 needs band armour
  // STRICTLY greater, scout32 needs zero armour memory, relief's
  // soloOkV22 vetoes a scout vs an armour holder. An APC holder is
  // contestable by a scout (freeze the bleed; the APC cannot out-trade
  // a contesting scout + centre fire the way an MBT holder can) when
  // the centre trade is at least even. MBT holders keep the arm34 path.
  // Unknown-holder arm: every sighted enemy MBT is accounted at centre
  // (none roaming in memory) — the holder is a non-MBT (dec876's APC
  // was never sighted: holderOf null, parked 0 for 1600t). A full-hp
  // scout probes; the apc40 recall hands back the tick an MBT holder
  // is sighted, bounding the 203f feed risk.
  const mbtAccounted40 = centre && memList.some(m => m.kind === "mbt") && !memList.some(m => m.kind === "mbt" && tickNow - m.last < 1200 && dist(m.x, m.y, centre.x, centre.y) > centre.radius + FP * 34);
  const apc40Trigger = (f) => f.dur >= 120 && (() => { const h = holderOf(f.ob); return (!!h && h.kind === "apc" && parkedArmN34(f.ob) === 1) || (!h && parkedArmN34(f.ob) === 0 && f.dur >= 200 && mbtAccounted40 && advForDispatch >= 1); })();
  const apc40Dispatch = !centreSafeForFlank && !emergFlankDispatch && usInCentre && !centreEmergency && advForDispatch >= 0 && usArmBand34 >= enemyArmourInCentre && friends.length >= 3 && sustainedFlanks.some(f => apc40Trigger(f));
  if (centreSafeForFlank || emergFlankDispatch || reliefFlankDispatch || mbtRelief29 || scout32Dispatch || arm34Dispatch || apc40Dispatch) {
    for (let wi32 = 0; wi32 < sustainedFlanks.length; wi32++) {
      const wf = sustainedFlanks[wi32];
      const fArmN31 = susArmN32[wi32];
      if (fArmN31 >= 3) continue; // v23: never contest a 3+ armour mass at a flank (v31 contests exactly-2 pairs below)
      const reliefOnly = !centreSafeForFlank && !emergFlankDispatch;
      // v34: the cumulative arm34 trigger (roaming holder) must not be
      // re-blocked by the continuous-dur relief gate it was built to bypass.
      if (reliefOnly && wf.dur < reliefDur && !arm34Trigger34(wf) && !apc40Trigger(wf)) continue;
      const existing = flankTasks.filter(t => t.idx === wf.idx);
      if (existing.length >= 2) continue;
      if (existing.length === 0 && new Set(flankTasks.map(t => t.idx)).size >= maxFlankTasks) break;
      const tasked = new Set(flankTasks.map(t => t.unitId));
      const othersInside = (u) => friends.some(f => f.id !== u.id && insideCentre(f));
      const cands = [];
      // v13 centre floor (dispatch side): an MBT may leave for a flank only if
      // the centre holders left behind are viable — m_9deb55a3be4d g2 dispatched
      // the healthy secondary while the primary held centre at hp42->7; the
      // primary died, centre bled 232t during the recall drive, game lost.
      // Viable = a remaining holder at >=40% hp (the sole-dispatch endgame
      // keeps its separate wide==0 condition below).
      // No wide-window escape here: the wide window is memory-based and reads
      // 0 whenever the closing armour is beyond sensor/LOS (9deb injection:
      // enemy MBT at dC14, contacts 0) — exactly when the floor must hold.
      // The sole-dispatch primary clause below keeps its own wide==0 gate.
      const holdersViable = (cand) => {
        // v26: band-engaged holders count (radius+16) — radius-only read the
        // staged primary at dC14 as absent and blocked the secondary's
        // relief dispatch for 200t (497 g1).
        const left = friends.filter(f => f.id !== cand.id && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16);
        return left.some(f => f.hp / f.maxHp >= 0.4);
      };
      if (mbtSecondary && !tasked.has(mbtSecondary.id) && mbtSecondary.hp / mbtSecondary.maxHp >= 0.3 && othersInside(mbtSecondary) && holdersViable(mbtSecondary)) cands.push(mbtSecondary);
      if (flankDuty && !tasked.has(flankDuty.id)) cands.push(flankDuty);
      for (const u of scouts) if (u !== centreDuty && u !== flankDuty && !tasked.has(u.id)) cands.push(u);
      if (centreDuty && !tasked.has(centreDuty.id) && friends.some(f => f.kind === "mbt" && insideCentre(f))) cands.push(centreDuty);
      // sole-MBT dispatch: when the flank holder is the only enemy armour left in
      // the picture (wide window clean, centre held by us), the primary may leave
      // centre to kill it — 3cc g1's 2v1 endgame had no other contester and the
      // scout contester died to the APC, freezing the deficit forever.
      // v22: the solo clause uses advForDispatch (a leaking holder counts as
      // alive) and never sends our LAST unit out while holding centre wins the
      // score race — cb54 t2341 dispatched the sole centre holder at lead 4973
      // on a phantom adv=1. A last-unit hunt is allowed only when staying loses
      // on score (lead + netRate*remaining < 0).
      const stayLoses = lead + netRate * remaining < 0;
      if (mbtPrimary && !tasked.has(mbtPrimary.id) && mbtPrimary.hp / mbtPrimary.maxHp >= 0.4 && ((othersInside(mbtPrimary) && holdersViable(mbtPrimary)) || (wideEnemyArmourNearCentre === 0 && usHeldCentreSince >= 0 && tickNow - usHeldCentreSince > 200 && advForDispatch >= 1 && (friends.length >= 2 || stayLoses)))) cands.push(mbtPrimary);
      const notBlacklisted = (u) => !(flankTaskFail && flankTaskFail.unitId === u.id && flankTaskFail.idx === wf.idx && tickNow < flankTaskFail.until);
      // v26: via-centre support only vs a SOFT flank holder AND only when
      // the centre trade is at risk — a missile holder's kill window does
      // not wait (mochi g1: delay raised F2 leak 1411->3748), and with our
      // armour already outnumbering centre the detour only starves the flank
      // (497 g1: scout held at centre t550-1150, F2 leak 1395).
      const softHolderNow = memList.some(m => tickNow - m.last < 300 && (m.kind === "scout" || m.kind === "drone" || m.kind === "apc") && dist(m.x, m.y, wf.ob.x, wf.ob.y) <= wf.ob.radius + FP * 4);
      const pushTask = (u, partnerId, r29, s32, a34, a40) => { const vc = reliefOnly && u.kind === "scout" && reliefTradeRisk && softHolderNow; flankTasks.push({ unitId: u.id, idx: wf.idx, since: tickNow, arrivedAt: 0, partnerId: partnerId != null ? partnerId : null, relief: reliefOnly, relief29: !!r29, scout32: !!s32, arm34: !!a34, apc40: !!a40, viaCentre: vc, soleDispatch: u.kind === "mbt" && !friends.some(f => f.id !== u.id && insideCentre(f)), deadline: tickNow + 400 + (vc ? 350 : 0) + Math.round(dist(u.x, u.y, wf.ob.x, wf.ob.y) / FP) * (u.kind === "scout" ? 6 : 12) });
        // v26: route a relief scout whose straight line crosses a contested
        // centre via the own-side stage corridor (497 g1: direct path wedged
        // in the centre hull pocket, pi cycling 1-6 for 700t).
        if (u.kind === "scout" && centre && enemyArmourInCentre >= 1 && !vc) {
          const dx = wf.ob.x - u.x, dy = wf.ob.y - u.y, L2 = dx * dx + dy * dy;
          const tt = L2 > 0 ? Math.max(0, Math.min(1, ((centre.x - u.x) * dx + (centre.y - u.y) * dy) / L2)) : 0;
          const px = u.x + dx * tt, py = u.y + dy * tt;
          if (dist(px, py, centre.x, centre.y) <= centre.radius + FP * 6) { const sV = st(u); sV.viaGoal = centre.stagePt; sV.lastVia = centre.stagePt; sV.viaD0 = dist(u.x, u.y, wf.ob.x, wf.ob.y); sV.path = null; sV.lastRepath = -999; }
        }
      };
      // v22 pair dispatch: raceAhead vs a strong armour holder with no favourable
      // solo trade — send MBT+scout together (2v1) instead of feeding singles, or
      // send nobody and ride the centre score. Centre floor: after the pair
      // leaves, a viable holder (>=40% hp) must remain inside centre, and total
      // tasks stay <= friends-1 so one unit is always untasked for centre duty.
      const pairViable = (mbtPick, scoutPick, addN) => {
        if (!mbtPick || !scoutPick) return false;
        if (flankTasks.length + (addN || 2) > friends.length - 1) return false;
        return friends.some(f => f.id !== mbtPick.id && f.id !== scoutPick.id && insideCentre(f) && f.hp / f.maxHp >= 0.4);
      };
      const holder = holderOf(wf.ob);
      const holderStrong = (!holder || holderIsArmour(holder)) && holderHpOf(holder) > 0.3;
      if (existing.length === 1) {
        // reinforcement: a solo task created while behind (or pre-gate) is now
        // mid-trade vs a strong holder with the race turned ahead — add the
        // complementary partner instead of letting it feed alone.
        const ex = existing[0];
        const exUnit = aliveById(ex.unitId);
        if (raceAhead && holderStrong && exUnit && tickNow - ex.since < 700 && flankTasks.length + 1 <= friends.length - 1) {
          const wantKind = exUnit.kind === "mbt" ? "scout" : "mbt";
          const partner = cands.find(u => u.kind === wantKind && notBlacklisted(u));
          if (partner && (wantKind === "scout" ? pairViable(exUnit, partner, 1) : pairViable(partner, exUnit, 1))) {
            ex.partnerId = partner.id;
            pushTask(partner, exUnit.id);
          }
        }
        continue;
      }
      // v26: relief pool admits the secondary MBT when our centre armour
      // outnumbers the enemy's (497 g1: relief scout's transit stalled in
      // the centre hull pocket for 800t; the secondary at centre had a
      // clear east corridor and outguns the scout holder). Trade-risk
      // relief stays scout-only so the armour trade is untouched (83ba).
      // v31 pair-flank contest (9adc: MBT+APC pair sole-held a w2 flank
      // 4437t/4497t at rate 4/tick = centre rate, so holding centre alone
      // only tied the race and lost on the head start; v23's mass gate
      // skipped every dispatch vs 2+ armour and v29 relief needs a soft
      // holder). Exactly-2 armour pairs are contestable by our own
      // MBT+scout pair when the centre trade is already won and the score
      // race is not being won by riding centre (netRate<=0 or staying
      // loses). 3+ masses keep the v23 skip above. The MBT task carries
      // relief29 persistence; enemy armour re-entering centre recalls it
      // via mbtCentreThreat.
      // v33: adv>=1 made the pair dispatch hostage to an early scout
      // kill — in 9adc g1 the enemy scout survived the opening MG trade
      // (cascade from the v33 weapons fallback), adv stayed 0, and the
      // pair never dispatched while F2 leaked 4506. A >=600t sustained
      // leak at netRate<=0 is a slow loss by riding centre (the v31
      // rationale), so the pair may go at adv>=0 then; the hp-sum gate
      // and centre floor below still bound the trade.
      // v33 gate robustification (9adc g1 GATE trace): the dispatch
      // window was a flicker — fArmN31 (400t memory) read 2 only at
      // t3000-3200 because parked holders beyond sensor range go
      // stale, wf.rate/netRate flickered 4->2 / 0->2 between samples,
      // and the hp gate failed with the blacklisted full-hp scout
      // unavailable. Parked holders (speed<2500) are trusted to 1200t
      // of memory for the pair count/hp (they barely move; artyLogic
      // already trusts parked holders to 600t), a >=600t sustained
      // leak satisfies the rate clause by itself, and a long leak
      // while trailing tolerates netRate<=2 (flicker-sized).
      const parkedArm31 = memList.filter(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, wf.ob.x, wf.ob.y) <= wf.ob.radius + FP * 16 && (tickNow - m.last < 400 || (m.speed < 2500 && tickNow - m.last < 1200)));
      const fArmN31p = parkedArm31.length;
      const fArmHp31p = parkedArm31.reduce((s, m) => s + m.hpFrac / FP, 0);
      if (fArmN31p === 2 && existing.length === 0 && (wf.rate >= 3 || wf.dur >= 600) && wf.dur >= 150 && (netRate <= 0 || lead + netRate * remaining < 0 || (wf.dur >= 600 && lead < 0 && netRate <= 2)) && enemyArmourInCentre === 0 && usInCentre && !centreLeak && !centreEmergency && (advForDispatch >= 1 || wf.dur >= 600) && mbtPrimary && mbtSecondary && !tasked.has(mbtSecondary.id) && mbtSecondary.hp / mbtSecondary.maxHp >= 0.4 && othersInside(mbtSecondary) && holdersViable(mbtSecondary) && notBlacklisted(mbtSecondary)) {
        // v33: pick the highest-hp scout partner — first-scout order
        // chose the hp40 centre scout in 9adc g1 and the hp-sum gate
        // (1.88 < 2.00) vetoed the pair at its one clean window (t3000),
        // while the full-hp scout passed it (2.27).
        const scout31 = cands.filter(u => u.kind === "scout" && notBlacklisted(u)).sort((a, b) => (b.hp / b.maxHp) - (a.hp / a.maxHp))[0];
        // v33: pair hp margin 1.35 (dispatch + mass recall) — at 1.15
        // the pair window was zero-width whenever the partner scout
        // had taken any damage (9adc: MBT 0.97 + scout 0.67 = 1.89 <
        // 2.00), and memory refresh on approach re-cancelled pairs
        // dispatched under a stale read. Contesting a 4/tick leak for
        // 600t+ is worth a slightly losing 2v2 hp trade; the centre
        // floor and netRate clauses still bound the risk.
        if (scout31 && pairViable(mbtSecondary, scout31) && fArmHp31p <= (mbtSecondary.hp / mbtSecondary.maxHp + scout31.hp / scout31.maxHp) * 1.25) {
          pushTask(mbtSecondary, scout31.id, true);
          pushTask(scout31, mbtSecondary.id);
          continue;
        }
      }
      // v34: single-armour flank holder — contest with our strongest MBT
      // while centre-band armour strictly outnumbers enemy centre armour.
      // The pick must leave a viable centre holder (holdersViable) and the
      // task carries arm34 so the recall filter keeps it only while the
      // post-dispatch centre balance stays >= even.
      if (arm34Eligible34(wf.ob) && existing.length === 0 && arm34Trigger34(wf) && usArmBand34 > enemyArmourInCentre && usInCentre && !centreEmergency && advForDispatch >= 0 && flankTasks.length + 1 <= friends.length - 1) {
        const pick34 = cands.filter(u => u.kind === "mbt" && notBlacklisted(u) && u.hp / u.maxHp >= 0.4 && othersInside(u) && holdersViable(u))
          .sort((a, b) => (b.hp / b.maxHp) - (a.hp / a.maxHp))[0];
        if (pick34) { pushTask(pick34, null, false, false, true); continue; }
      }
      // v44: unknown-holder sweep — a leaking flank held by a never-sighted
      // armour holder (3-armour draft parked beyond sensor) froze ec0d:
      // no memory -> no arm34 trigger -> pair sat at centre 4200t losing
      // on hill lock. After 600t of leak while trailing, sweep the flank
      // with secondary+scout; contact on approach arms the normal recall
      // filters if the holder outguns the pair.
      if (!holderOf(wf.ob) && existing.length === 0 && wf.dur >= 600 && usInCentre && enemyArmourInCentre === 0 && !centreEmergency && !centreLeak && lead < 0 && mbtPrimary && mbtSecondary && !tasked.has(mbtSecondary.id) && mbtSecondary.hp / mbtSecondary.maxHp >= 0.6 && othersInside(mbtSecondary) && holdersViable(mbtSecondary) && notBlacklisted(mbtSecondary)) {
        const scout44 = cands.filter(u => u.kind === "scout" && notBlacklisted(u) && u.hp / u.maxHp >= 0.5).sort((x, y) => (y.hp / y.maxHp) - (x.hp / x.maxHp))[0];
        if (scout44 && pairViable(mbtSecondary, scout44)) { pushTask(mbtSecondary, scout44.id, true); pushTask(scout44, mbtSecondary.id); continue; }
      }
      // v40: scout contest vs a lone APC flank holder at an even centre
      // trade (dec876). Nearest healthy scout; centreDuty only with a
      // viable MBT inside. The task carries apc40 so recall fires only
      // on centre emergency / holder turning MBT / armour mass.
      if (apc40Trigger(wf) && existing.length === 0 && usInCentre && !centreEmergency && advForDispatch >= 0 && usArmBand34 >= enemyArmourInCentre && flankTasks.length + 1 <= friends.length - 1) {
        const mbtInsideViable40 = friends.some(f => (f.kind === "mbt" || f.kind === "apc") && insideCentre(f) && f.hp / f.maxHp >= 0.4);
        const pick40 = cands.filter(u => u.kind === "scout" && notBlacklisted(u) && u.hp / u.maxHp >= (holderOf(wf.ob) ? 0.5 : 0.9) && (u !== centreDuty || mbtInsideViable40))
          .sort((a, b) => dist(a.x, a.y, wf.ob.x, wf.ob.y) - dist(b.x, b.y, wf.ob.x, wf.ob.y))[0];
        if (pick40) { pushTask(pick40, null, false, false, false, true); continue; }
      }
      // v32: contest a scout/unknown holder with zero armour memory at the
      // flank. Unknown holder (parked camper never sighted) is allowed only
      // with 3+ units alive and an MBT/APC floor inside centre; a known
      // soft holder (scout/drone) needs only the centre floor. The pick is
      // the nearest scout (APC only when no scout can go); an MBT is never
      // spent on a soft holder. soloOkV22 is bypassed deliberately: it
      // reads an unknown holder as full armour and vetoes the scout
      // exactly in the da79 picture (raceAhead + holderOf null).
      const knownSoft32 = !!holder && !holderIsArmour(holder);
      // v34: a parked armour holder beyond sensor range still counts — never
      // send the scout32 contest into a stale-memory MBT holder (203f g1).
      const soft32 = fArmN31 === 0 && parkedArmN34(wf.ob) === 0 && (!holder || knownSoft32) && (holder ? true : !armourOnlySeen34);
      if (soft32 && existing.length === 0 && wf.dur >= 150 && usInCentre && enemyArmourInCentre === 0 && !centreEmergency && !centreLeak && advForDispatch >= 0 && flankTasks.length + 1 <= friends.length - 1 && (knownSoft32 || friends.length >= 3)) {
        const mbtInsideViable32 = friends.some(f => (f.kind === "mbt" || f.kind === "apc") && insideCentre(f) && f.hp / f.maxHp >= 0.4);
        const scout32 = cands.filter(u => u.kind === "scout" && notBlacklisted(u) && u.hp / u.maxHp >= 0.5 && (u !== centreDuty || mbtInsideViable32))
          .sort((a, b) => dist(a.x, a.y, wf.ob.x, wf.ob.y) - dist(b.x, b.y, wf.ob.x, wf.ob.y))[0];
        const apc32 = !scout32 && mbtInsideViable32 ? friends.find(f => f.kind === "apc" && !tasked.has(f.id) && notBlacklisted(f)) : null;
        const pick32 = scout32 || apc32;
        if (pick32) { pushTask(pick32, null, false, true); continue; }
      }
      // v34: an unknown holder on an armour-only draft is an MBT — never feed
      // a relief scout into it; the arm34 MBT contest above owns that flank.
      const pool = (emergFlankDispatch ? cands.filter(u => u.kind === "scout") : reliefOnly ? cands.filter(u => u.kind === "scout" && u !== centreDuty) : cands).filter(u => soloOkV22(u, wf)).filter(u => !(u.kind === "scout" && armourOnlySeen34 && !holder));
      const pick = fArmN31 >= 2 ? null : pool.find(notBlacklisted); // v31: no solo dispatch into an armour pair (mass recall would cancel it next tick)
      if (pick) { pushTask(pick, null); continue; }
      // v29: flank-relief MBT rotation — secondary MBT only, soft holder
      // only, centre floor via holdersViable (partner >=40% hp in band).
      if (mbtRelief29 && reliefOnly && wf.dur >= 300 && mbtSecondary && !tasked.has(mbtSecondary.id) && mbtSecondary.hp / mbtSecondary.maxHp >= 0.4 && othersInside(mbtSecondary) && holdersViable(mbtSecondary) && notBlacklisted(mbtSecondary)) {
        const h29 = holderOf(wf.ob);
        if (h29 && !holderIsArmour(h29)) { pushTask(mbtSecondary, null, true); continue; }
      }
      if (raceAhead && holderStrong && !emergFlankDispatch) {
        const mbtPick = cands.find(u => (u.kind === "mbt" || u.kind === "apc") && notBlacklisted(u));
        const scoutPick = cands.find(u => u.kind === "scout" && notBlacklisted(u));
        if (pairViable(mbtPick, scoutPick)) { pushTask(mbtPick, scoutPick.id); pushTask(scoutPick, mbtPick.id); }
      }
    }
  }
  // v11 last-stand picture: <=2 units left — the last unit must deny the centre
  // bleed or score an empty flank, never park (5bc g1 sole scout looped at dC28
  // for 3200t while an MBT sole-held centre; both flanks empty and unscored).
  const lastStand = centreOpen && friends.length <= 2;
  const centreHolders = centre ? memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 2) : [];
  const centreHolderN = centreHolders.length;
  const centreHolderHp = centreHolders.reduce((mx, m) => Math.max(mx, m.hpFrac / FP), 0);
  const emptyFlanks = objectives.map((ob, i) => i).filter(i => i !== centreIdx && !(objState[i] && objState[i].owner === 1 - SIDE && objState[i].state === "held") && !memList.some(m => tickNow - m.last < 200 && dist(m.x, m.y, objectives[i].x, objectives[i].y) <= objectives[i].radius + FP * 6));
  // v44: frozen-centre flank capture — centre contested by an unseen
  // far-edge holder, scouts dead, score frozen while trailing (ec0d:
  // pair sat at centre 4200t, flanks empty, hill-lock loss). The
  // secondary captures the nearest empty flank (+2/t beats contested
  // 0); arm34 recall hands it back if centre armour balance flips.
  if (false && scoreFrozen && usInCentre && lead < 0 && enemyArmourInCentre === 0 && emptyFlanks.length && mbtPrimary && mbtSecondary && !flankTasks.some(t => t.unitId === mbtSecondary.id) && mbtSecondary.hp / mbtSecondary.maxHp >= 0.6 && insideCentre(mbtPrimary) && mbtPrimary.hp / mbtPrimary.maxHp >= 0.4) {
    const capIdx44 = emptyFlanks.slice().sort((x, y) => dist(mbtSecondary.x, mbtSecondary.y, objectives[x].x, objectives[x].y) - dist(mbtSecondary.x, mbtSecondary.y, objectives[y].x, objectives[y].y))[0];
    flankTasks.push({ unitId: mbtSecondary.id, idx: capIdx44, since: tickNow, arrivedAt: 0, partnerId: null, relief: false, relief29: false, scout32: false, arm34: true, apc40: false, viaCentre: false, soleDispatch: false, deadline: tickNow + 400 + Math.round(dist(mbtSecondary.x, mbtSecondary.y, objectives[capIdx44].x, objectives[capIdx44].y) / FP) * 12 });
  }
  const flankLeakUnknown34 = sustainedFlanks.some(f => !holderOf(f.ob));
  // v41 squad picture: parked untouched armour in the centre band —
  // the squad focus target while a hunt is on (per-MBT hunt gating
  // stays in mbtLogic; the partner's turret joins via this shared read)
  let parkedSquad41 = null;
  if (centre) for (const m of memList) {
    if (m.kind !== "mbt" && m.kind !== "apc") continue;
    if (tickNow - m.last > 400 || m.hpFrac < FP * 0.9 || m.speed >= 2500) continue;
    const dcS41 = dist(m.x, m.y, centre.x, centre.y);
    if (dcS41 <= centre.radius + FP * 3 || dcS41 > centre.radius + FP * 20) continue;
    if (!parkedSquad41 || m.hpFrac > parkedSquad41.hpFrac) parkedSquad41 = m;
  }
  // v48 turret pair focus: both MBTs in an armour brawl converge turrets
  // on ONE hull (3434 g2: focus flip-flop + fallback swings split fire,
  // 2v3 trade lost with enemy hp28/110 alive). Shared pick with
  // hysteresis; applied at the liveTarget layer only (the myTarget
  // override route derailed entry). Missile hunts/latch keep priority
  // inside mbtLogic.
  let pairTgt48 = null;
  {
    const armC48 = o.contacts.filter(c => c.kind === "mbt" || c.kind === "apc");
    const brawlCommitted48 = centre && mbts.some(m => dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 4);
    const bothIn48 = brawlCommitted48 && mbts.length >= 2 && mbts.every(m => armC48.some(c => distT(m.x, m.y, c.x, c.y) <= 20));
    const armMemN48 = memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 600).length;
    if (bothIn48 && armC48.length >= 2 && (armC48.length >= 3 || armMemN48 >= 3) && !o.contacts.some(c => c.kind === "missile") && !missileThreat) {
      const hp48 = (c) => (c.hpFrac / FP) * ((R.units[c.kind] && R.units[c.kind].hp) || 100);
      const cx48 = (mbts[0].x + mbts[1].x) / 2, cy48 = (mbts[0].y + mbts[1].y) / 2;
      const score48 = (c) => (hp48(c) <= 34 ? 0 : 1000) + hp48(c) * 2 + distT(cx48, cy48, c.x, c.y) * 1.5;
      // v48b: candidate must be in BOTH guns' brawl (<=22t from each
      // MBT) and the pick agrees with squad focus unless another hull
      // is clearly more finishable — a divergent pair pick fought the
      // movement target and flipped brawler 3668339987.
      const cached48 = (pairTgt48Id != null && tickNow - pairTgt48Last < 4) ? armC48.find(c => c.id === pairTgt48Id) : null;
      if (cached48 && mbts.every(m => distT(m.x, m.y, cached48.x, cached48.y) <= 22)) pairTgt48 = cached48;
      const cand48 = pairTgt48 ? [] : armC48.filter(c => mbts.every(m => distT(m.x, m.y, c.x, c.y) <= 22));
      let best48 = null, bs48 = 1e9;
      for (const c of cand48) { const sc48 = score48(c); if (sc48 < bs48) { bs48 = sc48; best48 = c; } }
      if (best48) {
        const foc48 = (focus && (focus.kind === "mbt" || focus.kind === "apc") && cand48.some(c => c.id === focus.id)) ? focus : null;
        if (foc48 && !(hp48(best48) <= 34 && hp48(foc48) > hp48(best48) + 25)) best48 = foc48;
        const cur48 = cand48.find(c => c.id === pairTgt48Id) || null;
        if (cur48 && hp48(cur48) > 0 && !(hp48(best48) <= 34 && hp48(cur48) > hp48(best48) + 25) && score48(best48) > score48(cur48) - 60) pairTgt48 = cur48;
        else pairTgt48 = best48;
      }
      if (pairTgt48 && !cached48) { pairTgt48Id = pairTgt48.id; pairTgt48Last = tickNow; }
    } else if (pairTgt48Id != null && tickNow - pairTgt48Last > 200) pairTgt48Id = null;
  }
  // v48 flank finish: a finishable sole flank holder (hp<=34, parked,
  // alone) bleeds 2/t for ~700t+ while the squad orbits centre vs
  // hulls it cannot kill (daf1 g2 APC hp11-27). Dispatch ONE unit
  // (MBT first) to finish it; bounded by centre cover + no live
  // centre armour trade for the dispatched unit.
  let flankFinish48 = (tickNow - (flankFinishTick48 || 0) < 10) ? flankFinishCache48 : null;
  if (!flankFinish48 && centre && centreOpen && enemyArmourInCentre === 0 && !o.contacts.some(c => c.kind === "missile")) {
    for (const l48 of leaks) {
      if (l48.idx === centreIdx || !l48.held) continue;
      const dur48 = l48.since >= 0 ? tickNow - l48.since : 0;
      if (dur48 < 120) continue;
      const ob48 = l48.ob;
      const holders48 = memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 1200 && (m.speed || 0) < 2500 && dist(m.x, m.y, ob48.x, ob48.y) <= ob48.radius + FP * 4 && (m.hpFrac / FP) * ((R.units[m.kind] && R.units[m.kind].hp) || 100) <= 34);
      if (holders48.length !== 1) continue;
      const h48 = holders48[0];
      if (h48.kind === "mbt" && memList.filter(x => (x.kind === "mbt" || x.kind === "apc") && tickNow - x.last < 900).length < 3) continue;
      const others48 = memList.some(m => m.id !== h48.id && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 900 && dist(m.x, m.y, ob48.x, ob48.y) <= ob48.radius + FP * 16);
      if (others48) continue;
      const mbtCand48 = mbts.filter(m => m.hp / m.maxHp >= 0.35 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(m.x, m.y, c.x, c.y) <= 22)).sort((a, b) => distT(a.x, a.y, ob48.x, ob48.y) - distT(b.x, b.y, ob48.x, ob48.y))[0];
      const scoutCand48 = scouts.filter(sc => sc.hp / sc.maxHp >= 0.5 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(sc.x, sc.y, c.x, c.y) <= 18)).sort((a, b) => distT(a.x, a.y, ob48.x, ob48.y) - distT(b.x, b.y, ob48.x, ob48.y))[0];
      const unit48 = mbtCand48 || scoutCand48;
      if (!unit48) continue;
      const cover48 = friends.some(f => f.id !== unit48.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius) || (centreState && centreState.owner === SIDE && centreState.state === "held");
      if (!cover48 && friends.length > 1) continue;
      flankFinish48 = { idx: l48.idx, ob: ob48, holder: h48, unitId: unit48.id };
      break;
    }
  }
  flankFinishCache48 = flankFinish48; flankFinishTick48 = tickNow;
  // v48 last-armour search (f9f3 family): a fresh enemy MBT parked
  // beyond sensor range (dC26, never sighted) is invisible to every
  // memory-gated hunt — parked41 needs <250t freshness, loneArm41
  // needs the hull in seen41 at all. When we lead big with NO fresh
  // armour memory and no armour contact, sweep the enemy-side ring
  // with one scout (MBT only if no scout lives) until contact arms
  // the normal hunt/converge math.
  let search48 = null;
  {
    const leadS48 = o.score[SIDE] - o.score[1 - SIDE];
    const freshArm48 = memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400);
    const seenArm48 = [...seen41.values()].filter(m => m.kind === "mbt" || m.kind === "apc");
    const anyArmContact48 = o.contacts.some(c => c.kind === "mbt" || c.kind === "apc");
    if (centre && centreOpen && tickNow > 800 && leadS48 > 800 && !freshArm48 && !anyArmContact48 && seenArm48.length >= 1 && (seenArm48.length >= 2 || seenArm48.some(m => m.hpFrac <= FP * 0.55)) && enemyArmourInCentre === 0 && !missileMem && !o.contacts.some(c => c.kind === "missile") && (usInCentre || (centreState && centreState.owner === SIDE))) {
      const mbtIn48 = friends.some(f => f.kind === "mbt" && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 4);
      let unitS48 = null;
      const scoutsS48 = friends.filter(f => f.kind === "scout" && f.hp / f.maxHp >= 0.5);
      if (scoutsS48.length && mbtIn48) unitS48 = scoutsS48.sort((a, b) => (b.hp / b.maxHp) - (a.hp / a.maxHp))[0];
      else if (!friends.some(f => f.kind === "scout")) { const mbtsS48 = friends.filter(f => f.kind === "mbt"); if (mbtsS48.length >= 2 && mbtIn48) unitS48 = mbtsS48.sort((a, b) => (b.hp / b.maxHp) - (a.hp / a.maxHp))[0]; }
      if (unitS48) {
        const stale48 = seenArm48.filter(m => tickNow - m.last > 400 && tickNow - m.last < 1500 && m.hpFrac > FP * 0.55).sort((a, b) => b.last - a.last)[0];
        let goalS48;
        if (stale48) goalS48 = [stale48.x, stale48.y];
        else {
          const baseS48 = Math.atan2(enemySpawnPt[1] - centre.y, enemySpawnPt[0] - centre.x);
          const offS48 = [-1.2, -0.8, -0.4, 0, 0.4, 0.8, 1.2, 1.6][Math.floor(tickNow / 200) % 8];
          const rS48 = centre.radius + FP * 18;
          goalS48 = [centre.x + Math.cos(baseS48 + offS48) * rS48, centre.y + Math.sin(baseS48 + offS48) * rS48];
        }
        search48 = { unitId: unitS48.id, goal: goalS48 };
      }
    }
  }
  const shared = { draftOk44, armourOnlySeen34, flankLeakUnknown34, parkedPair30, droneCentre30, mbtFar30, o, focus, centre, centreOpen, centreSiege, centrePush, centreLeak, flankLeak, leaks, objState, centreState, centreDuty, flankDuty, mbtPrimary, mbtSecondary, usInCentre, centreDutyInside, enemyArmourInCentre, enemyArmourNearCentre, wideEnemyArmourNearCentre, usHeldCentreSince, mbtSupportNearCentre, fArmourNearCentre, scoreFrozen, flankQuiet, handover, centreVacant, centreEmptyDur, defensive, desperate, friends, memList, artyMemShared, enemyNear, enemyArmorNear, armorCountNear, missileMem, missileThreat, droneThreat, flankTasks, lastStand, centreHolderN, centreHolderHp, emptyFlanks, parkedSquad41, pairTgt48, flankFinish48, search48 };

  const orders = [];
  for (const u of friends) {
    const order = { id: u.id };
    const hpFrac = u.hp / u.maxHp;

    if (u.kind === "mbt") { const sup = mbtSupport.get(u.id) || { ready: true, eta: 0, otherAlive: false }; shared.hpFrac = hpFrac; shared.role = u === mbtPrimary ? "primary" : "secondary"; shared.supportReady = sup.ready; shared.supportETA = sup.eta; shared.otherMbtAlive = sup.otherAlive; mbtLogic(u, order, shared); }
    else if (u.kind === "artillery") artyLogic(u, order, { ...shared, hpFrac, mbt: mbtPrimary });
    else if (u.kind === "apc") apcLogic(u, order, { ...shared, hpFrac });
    else if (u.kind === "scout") { shared.hpFrac = hpFrac; shared.duty = dutyOf(u); shared.mbt = mbtPrimary; scoutLogic(u, order, shared); }
    else genericLogic(u, order, { o, focus, centre, friends });

    // artillery-warning dodge runs AFTER logic so it overrides movement (v4 bug: logic
    // halt-to-shoot overwrote the dodge and parked MBTs were shelled to death)
    if (o.incoming && o.incoming.length) {
      for (const inc of o.incoming) {
        if (inc.ticks <= 30 && dist(u.x, u.y, inc.x, inc.y) <= FP * 5.2) {
          const away = angleTo(inc.x, inc.y, u.x, u.y);
          const perp = (away + FULL / 4) & (FULL - 1);
          const rad = (perp / FULL) * 2 * Math.PI;
          const gx = u.x + Math.cos(rad) * FP * 8, gy = u.y + Math.sin(rad) * FP * 8;
          const [gtx, gty] = tileOf(gx, gy);
          const goal = passAt(gtx, gty) ? [gx, gy] : [u.x + Math.cos(rad + Math.PI) * FP * 8, u.y + Math.sin(rad + Math.PI) * FP * 8];
          moveToward(u, goal, FP * 0.5, order, {});
          break;
        }
      }
    }
    orders.push(order);
  }

  const out = { units: orders };
  if (tickNow % 300 === 0) out.say = centreSiege ? "sieging centre, arty on holders" : centreOpen ? "centre push, focus fire" : "flanks first, centre at 25s";
  return out;
}

function armourBalance(u, ctx) {
  // hp-weighted armour balance around u: enemy armour (fresh memory <160t, within 34 tiles)
  // vs friendly armour (mbt/apc within 24 tiles). v4 disengages from losing 1v2 trades.
  let eHp = 0, eN = 0;
  for (const m of ctx.memList) {
    if (tickNow - m.last > 160) continue;
    if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile") continue;
    if (distT(u.x, u.y, m.x, m.y) <= 34) { eHp += (m.hpFrac / FP) * (R.units[m.kind].hp || 100); eN++; }
  }
  let fHp = 0, fHpNear = 0;
  for (const f of ctx.friends) {
    if (f.kind !== "mbt" && f.kind !== "apc") continue;
    const fd = distT(u.x, u.y, f.x, f.y);
    if (fd <= 24) fHp += f.hp;
    if (fd <= 16) fHpNear += f.hp;
  }
  return { eHp, eN, fHp, fHpNear, outnumbered: eN >= 2 && eHp > Math.max(1, fHp) * 1.15, losing: eN >= 1 && eHp > Math.max(1, fHp) * 1.2 };
}

function smokeBlocks46(x1, y1, x2, y2, smokes) {
  if (!smokes || !smokes.length) return false;
  const dx46 = x2 - x1, dy46 = y2 - y1, len246 = dx46 * dx46 + dy46 * dy46;
  for (const sm46 of smokes) {
    let t46 = len246 > 0 ? ((sm46.x - x1) * dx46 + (sm46.y - y1) * dy46) / len246 : 0;
    t46 = Math.max(0, Math.min(1, t46));
    const px46 = x1 + dx46 * t46, py46 = y1 + dy46 * t46;
    if (Math.hypot(sm46.x - px46, sm46.y - py46) < sm46.radius) return true;
  }
  return false;
}

function losClear44(x1, y1, x2, y2, sensor) {
  const d = dist(x1, y1, x2, y2);
  if (d > sensor * FP) return false;
  const [stx, sty] = tileOf(x1, y1), [ttx, tty] = tileOf(x2, y2);
  const h0 = heightAt(stx, sty) + 6, h1 = heightAt(ttx, tty) + 3; // sim LOS eye heights (observer 6, target 3)
  const steps = Math.max(1, Math.floor(d / 32768)); // sim LOS sampling
  let eff = sensor, lastT = -1;
  for (let i = 1; i < steps; i++) {
    const t = i / steps;
    const x = x1 + (x2 - x1) * t, y = y1 + (y2 - y1) * t;
    const tx = Math.floor(x / FP), ty = Math.floor(y / FP);
    if (!inMap(tx, ty)) return false;
    if (heightAt(tx, ty) > h0 + (h1 - h0) * t) return false;
    const id = ty * W + tx;
    if (id !== lastT) {
      lastT = id;
      const cls = MAP.terrain[id];
      if (cls === 6) return false;
      if (cls === 1) { eff *= 0.85; if (d / FP > eff) return false; }
    }
  }
  if (MAP.terrain[tty * W + ttx] === 1) { eff *= 0.85; if (d / FP > eff) return false; }
  return true;
};

// v45: shell-accurate lane check. Direct shells fly z = shooterGround+5 ->
// targetGround+3 (sim fireDirect/urbanShellFlies: wall if tile height > z(t),
// blocksSight terrain, >=4 forest). lineBlocked's sight-line+20 slack both
// wastes reloads on lip-blocked shots and vetoes memory-fire exactly where
// the shell clears. 1-unit slack biases against false blocks.
function shellLaneClear45(ax, ay, bx, by) {
  const d = dist(ax, ay, bx, by);
  if (d < FP) return true;
  const [stx, sty] = tileOf(ax, ay), [ttx, tty] = tileOf(bx, by);
  const z0 = heightAt(stx, sty) + 5, z1 = heightAt(ttx, tty) + 3;
  const steps = Math.max(2, Math.ceil(d / (FP / 3)));
  let forestTiles = 0, lastForest = -1;
  for (let i = 1; i < steps; i++) {
    const t = i / steps;
    const tx = Math.floor((ax + (bx - ax) * t) / FP), ty = Math.floor((ay + (by - ay) * t) / FP);
    if (!inMap(tx, ty)) return false;
    const cls = MAP.terrain[ty * W + tx];
    if (cls === 6 || cls === 8) return false;
    if (cls === 1) { const id = ty * W + tx; if (id !== lastForest) { forestTiles++; lastForest = id; if (forestTiles >= 4) return false; } }
    if (heightAt(tx, ty) > z0 + (z1 - z0) * t + 1) return false;
  }
  return true;
}
// v45: a <=5hp armour memory unseen for >30t is a corpse (3257 g2: the dead
// mbt#1 hp3 memory hijacked both MBTs' target selection for 220t+ via
// finishArm43 while mbt#2 hp160 killed mbt#5 point-blank).
function likelyDead45(m) {
  if (!m || (m.kind !== "mbt" && m.kind !== "apc")) return false;
  const hp45 = (m.hpFrac / FP) * ((R.units[m.kind] && R.units[m.kind].hp) || 100);
  return hp45 > 0 && hp45 <= 5 && tickNow - m.last > 30;
}

function mbtLogic(u, order, ctx) {
  const { o, focus, centre, centreOpen, centreLeak, hpFrac, defensive, desperate, friends, missileThreat, droneThreat, role } = ctx;
  const s = st(u);
  const spec = R.units.mbt;
  let myTarget = focus && focus.kind !== "drone" ? focus : null;
  // v43: a one-shell armour memory (hp<=30) within 12t, seen
  // <250t ago, outranks a missile target for movement — the
  // hull shot the missile twice while the hp2 MBT sat unseen
  // 4t away and the missile volleys killed it (hunter
  // 1070406884). Charge to regain contact and finish it.
  let finishArm43 = null;
  if (!o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc"))) {
    for (const m of ctx.memList) {
      if ((m.kind === "mbt" || m.kind === "apc") && !likelyDead45(m) && (m.hpFrac / FP) * (R.units[m.kind].hp || 100) <= 30 && tickNow - m.last < 250 && distT(u.x, u.y, m.x, m.y) <= 12) { finishArm43 = m; break; }
    }
  }
  // v46 finish latch: contact hpFrac is quantized to eighths, so a live
  // hp9 MBT reads hpFrac 0 and corpse inference deletes its memory at
  // age>30 under smoke (0745 g2: finishable forgotten at t590, killed
  // t821). Latch the finishable's last position per-MBT so targeting and
  // memory-fire survive the deletion; corpse inference still governs
  // every other consumer (alive counts, hunt, converge).
  if (finishArm43 && finishArm43.hpFrac === 0) s.finishLatch46 = { ...finishArm43 };
  else if (s.finishLatch46 && (o.contacts.some(c => c.id === s.finishLatch46.id) || tickNow - s.finishLatch46.last >= 200 || distT(u.x, u.y, s.finishLatch46.x, s.finishLatch46.y) > 20 || s.latchFired46 === s.finishLatch46.id)) s.finishLatch46 = null;
  if (finishArm43 && (!myTarget || myTarget.kind === "missile")) myTarget = finishArm43;
  else if (!finishArm43 && s.finishLatch46 && (!myTarget || myTarget.kind === "missile" || ((myTarget.kind === "mbt" || myTarget.kind === "apc") && (myTarget.hpFrac / FP) * ((R.units[myTarget.kind] && R.units[myTarget.kind].hp) || 100) > 30)) && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc")) && (smokeBlocks46(u.x, u.y, s.finishLatch46.x, s.finishLatch46.y, o.smokes) || !losClear44(u.x, u.y, s.finishLatch46.x, s.finishLatch46.y, 20))) myTarget = s.finishLatch46;
  if (!myTarget) {
    // hunt: nearest fresh armour memory (forest contacts flicker; without this the MBT
    // oscillates between edge point and target and never closes)
    let bd = 42;
    for (const m of ctx.memList) {
      if (tickNow - m.last > 240) continue;
      if (likelyDead45(m)) continue;
      if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile" && m.kind !== "artillery") continue;
      const d = distT(u.x, u.y, m.x, m.y);
      if (d < bd) { bd = d; myTarget = m; }
    }
  }
  // v45 pair focus: exactly one enemy armour left alive in memory and both
  // MBTs up — both turrets/goals on it (3257 g2 t1015: 2v1 vs hp160 became
  // mbt#5 point-blank solo + mbt#4 reversing away; mbt#2 took no damage for
  // 500t). A live missile contact keeps its own priority paths.
  const aliveArm45 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && !likelyDead45(m) && tickNow - m.last < 600);
  // v45b scope: hunter pictures (1 MBT + missile/drone) must not be dragged
  // onto the armour memory — missile hunt keeps priority whenever a missile
  // is live, remembered fresh, or threatening (house hunter bisect).
  const pairFocus45 = aliveArm45.length === 1 && ctx.otherMbtAlive && !o.contacts.some(c => c.kind === "missile") && !ctx.missileThreat && !(ctx.missileMem && tickNow - ctx.missileMem.last < 300) && (tickNow - aliveArm45[0].last < 300 || (centre && distT(aliveArm45[0].x, aliveArm45[0].y, centre.x, centre.y) <= centre.radius / FP + 24));
  if (pairFocus45) myTarget = o.contacts.find(c => c.id === aliveArm45[0].id) || aliveArm45[0];
  // v48 flank finish (MBT dispatch): this hull owns the finishable sole
  // flank holder — target it for movement/band-trade. Bounded: shared
  // dispatch already requires no armour contact <=22t for this hull
  // and centre cover; drop the tasking the tick a live centre trade
  // appears (armour contact <=22t that is not the holder).
  const ff48 = (ctx.flankFinish48 && ctx.flankFinish48.unitId === u.id && hpFrac >= 0.3 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && c.id !== ctx.flankFinish48.holder.id && distT(u.x, u.y, c.x, c.y) <= 22)) ? ctx.flankFinish48 : null;
  if (ff48) myTarget = o.contacts.find(c => c.id === ff48.holder.id) || ff48.holder;
  const nearFlank = nearFlankIdx >= 0 ? objectives[nearFlankIdx] : null;
  const primary = role === "primary";
  // secondary MBT supports centre whenever centre is not secure (v4b replay: secondary
  // parked on the flank at dC30 while the primary died 1v2 vs MBT+artillery). It guards
  // the near flank only while centre is held by us with no enemy armour near it.
  const primaryHurt = !ctx.mbtPrimary || ctx.mbtPrimary.hp / ctx.mbtPrimary.maxHp < 0.85;
  // v5: "secure" must survive a wide memory window — b584's secondary left centre while
  // two enemy MBTs sat at dC21 (outside the old 14-tile/160t window) and never returned
  const centreSecure = ctx.centreState && ctx.centreState.owner === SIDE && ctx.centreState.state === "held" && ctx.enemyArmourNearCentre === 0 && ctx.wideEnemyArmourNearCentre === 0 && ctx.usHeldCentreSince >= 0 && tickNow - ctx.usHeldCentreSince > 150;
  // forest concealment hides enemy armour from memory, so "secure" lies: any live enemy
  // artillery in memory also pulls the secondary to centre (primary was shelled 1v2)
  const artyThreat = ctx.memList.some(m => m.kind === "artillery" && tickNow - m.last < 900) || tickNow - lastShellTick < 400;
  // v23: the secondary guards the near flank only against <=1 armour there —
  // centreSecure read true while a 3-MBT mass sat at F2 (1bad g1 t688-894: the
  // secondary drove solo into the mass's return lane and died). A mass at the
  // flank pulls the secondary back to centre; we fight the mass together.
  const flankMassNear = nearFlank ? ctx.memList.filter(m => tickNow - m.last < 400 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, nearFlank.x, nearFlank.y) <= nearFlank.radius + FP * 16).length : 0;
  let homeOb = primary ? centre : ((centreLeak || primaryHurt || ctx.enemyArmourNearCentre > 0 || artyThreat || !centreSecure || ctx.handover || flankMassNear >= 2) ? centre : (nearFlank || centre));
  // v9: flank-contest assignment overrides home — this MBT owns the leaking flank
  // until the holder is gone (assignment cleared centrally on centre emergency)
  const myFlankTask = (ctx.flankTasks || []).find(t => t.unitId === u.id) || null;
  if (myFlankTask) homeOb = objectives[myFlankTask.idx] || homeOb;
  if (ff48 && !myFlankTask) homeOb = ff48.ob;
  // v21: nav-arrival aids (capture scaling, path-keep, pi-progress) apply only to
  // flank-bound units — centre trades keep v20 nav exactly (hunter parity)
  s.flankNav = (myFlankTask || (homeOb && homeOb !== centre)) ? 1 : 0;
  // v31: pair-flank contest sync — this MBT's support is its tasked scout
  // partner at the same flank, not the other MBT at centre. The centre-trade
  // sync-wait (commitBlocked/regroup on supportETA) stalled the 9adc pair
  // MBT at dF 25-41 for 750t until the nav-fail deadline cancelled the task,
  // and armour-only balance reads the pair trade as outnumbered (scout MG
  // dps uncounted). Exempt those three gates while the partner scout is
  // alive and tasked to this flank; centre-threat recall stays central.
  const pair31Partner = myFlankTask && myFlankTask.partnerId != null ? friends.find(f => f.id === myFlankTask.partnerId) : null;
  const pair31Sync = !!(pair31Partner && (ctx.flankTasks || []).some(t => t.unitId === pair31Partner.id && t.idx === myFlankTask.idx));
  const bal = armourBalance(u, ctx);
  // v36: enemy armour count in memory (hop gating), computed once
  let armourMemN36 = 0;
  for (const m of ctx.memList) if ((m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400) armourMemN36++;
  // v40: 1200t-trust armour count (mbt/apc/missile) — flank-roaming MBTs
  // leave sensor range for 400t+ in 3-armour split pictures, so the 400t
  // count flickered under 3 and the v39 front-arc scope shut off mid-trade
  // (c4ecc: lead MBT took side/rear hits 1v1 vs the parked centre MBT).
  let armourMem40 = 0;
  for (const m of ctx.memList) if ((m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 1200) armourMem40++;
  // v5: disengage at 80% hp, not 62% — a228's MBT traded stationary 1v2 until 62% and
  // was already dead by the time the fallback mattered
  // v6: a 2v1 can still be a losing trade on hp (a03: our 84+37 vs their fresh 160);
  // the weakest friendly armour falls back to band range, the stronger keeps contesting
  const weakestArmour = !friends.some(f => (f.kind === "mbt" || f.kind === "apc") && f.id !== u.id && f.hp < u.hp);
  const disengage = ((bal.outnumbered && hpFrac < 0.8) || (bal.losing && hpFrac < 0.55 && weakestArmour)) && !desperate && !pair31Sync;
  // v5 lane-unblock tracking: a friendly hull in the firing lane silently zeroed our
  // fire output in a228 (7 shells all game); sidestep out of the lane if it persists
  const liveTgt0 = focus && focus.kind !== "drone" ? focus : null;
  const laneFriendBlocked = liveTgt0 && dist(u.x, u.y, liveTgt0.x, liveTgt0.y) <= spec.gun.maxRange && friendlyInLane(u, liveTgt0.x, liveTgt0.y, friends) && !lineBlocked(u.x, u.y, liveTgt0.x, liveTgt0.y);
  // v7: cumulative lane-block counter (v6 reset on any single unblocked tick; an
  // orbiting blocker flickered it and the sidestep never fired — ec01 g2: primary
  // lane-blocked 782/1584 in-range ticks, 6 shells all game)
  if (laneFriendBlocked) s.laneBlockN = Math.min(80, (s.laneBlockN || 0) + 1);
  else s.laneBlockN = Math.max(0, (s.laneBlockN || 0) - 2);

  // resupply when nearly dry and nothing in range (never abandon a leaking centre while we
  // are its only inside unit)
  const anyNear = o.contacts.some(c => distT(u.x, u.y, c.x, c.y) < 34);
  const soleInside = centre && dist(u.x, u.y, centre.x, centre.y) <= centre.radius && !friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius);
  // v41 (aadbf g1/g2 + e806 g2, 3MBT parked-closer): one enemy MBT parks
  // in the centre band at full hp, never targeted (focus always prefers
  // the damaged hulls), while our pair trades sequentially against the
  // other two and gets crippled; the fresh parked MBT then closes the
  // endgame against hp15-94 hulls and eliminates us while we lead by
  // 12000+ on objectives (aadbf: 12304-4 and 12774-1320 losses). Two
  // repairs: hunt41 sends the fresher MBT to kill the parked untouched
  // armour midgame while the partner holds centre; survive41/converge41
  // close the lone-armour endgame — converge both hulls when combined
  // hp wins the trade, else split to the flanks and kite (the lone MBT
  // can chase only one scorer; the lead + hill lock finish the game).
  const lead41 = o.score[SIDE] - o.score[1 - SIDE];
  const hpOf41 = (m) => (m.hpFrac / FP) * (R.units[m.kind].hp || 100);
  // v42: an enemy armour last seen at <=55% hp and unseen for 600t is
  // presumed dead for lone-armour reads — b67d g1: mbt#6 died t1090 at
  // hp0.525 last-seen, the 0.16/250t rule kept aliveArm41=2 all game,
  // survive41 never fired, and the sole hp59 MBT settled at centre and
  // was eliminated by the fresh parked MBT while leading 2567.
  // v45: corpse tier — <=0.25hp unseen 150t+ with a friendly hull within
  // 6t LOS-clear of the memory point is dead for lone-armour reads too
  // (dec8 g2: converge41 chased the dead mbt#6 memory at centre for 400t
  // while the APC scored the flank unopposed).
  const presumedDead41 = (m) => (m.hpFrac <= FP * 0.16 && tickNow - m.last >= 250) || (m.hpFrac <= FP * 0.55 && tickNow - m.last >= 600);
  const presumedDeadConv45 = (m) => presumedDead41(m) || (m.hpFrac <= FP * 0.25 && tickNow - m.last >= 150 && centre && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 8 && friends.some(f => f.alive && !(R.units[f.kind] && R.units[f.kind].air) && distT(f.x, f.y, m.x, m.y) <= 6 && losClear44(f.x, f.y, m.x, m.y, (R.units[f.kind] && R.units[f.kind].sensor) || 20)));
  const seenArm41 = [...seen41.values()].filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 1500);
  const aliveArm41 = seenArm41.filter(m => !presumedDead41(m));
  // v42 scope: the widened presumed-dead rule is an armour read
  // (b67d hull died at hp0.525 unseen) — a missile at hp<=0.55
  // unseen 600t is NOT dead, and reading it dead arms lone-armour
  // converge/survive into live missile locks (house hunter
  // endgames). Missiles keep the v41 rule.
  const missileAlive41 = [...seen41.values()].some(m => m.kind === "missile" && tickNow - m.last < 900 && !(m.hpFrac <= FP * 0.16 && tickNow - m.last >= 250));
  const artyAlive41 = [...seen41.values()].some(m => m.kind === "artillery" && tickNow - m.last < 900);
  const engineer41 = [...seen41.values()].some(m => m.kind === "engineer" && tickNow - m.last < 600);
  // engineer scope (house holder bisect): a repairing engineer breaks
  // both the converge hp math and presumed-dead reads (holder 76-4
  // with the endgame live, 78-2 without) — no lone-armour endgame
  // while an engineer is in recent memory.
  const aliveArm45c = seenArm41.filter(m => !presumedDeadConv45(m));
  const loneArm41 = (tickNow > 900 && aliveArm45c.length === 1 && !missileAlive41 && !artyAlive41 && !engineer41 && tickNow - aliveArm45c[0].last < 1200) ? aliveArm45c[0] : null;
  const loneArmSurv41 = (tickNow > 900 && aliveArm41.length === 1 && !missileAlive41 && !artyAlive41 && !engineer41 && tickNow - aliveArm41[0].last < 1200) ? aliveArm41[0] : null;
  const myMbtHp41 = friends.filter(f => f.kind === "mbt").reduce((s2, f) => s2 + f.hp, 0);
  const partner41 = friends.find(f => f.id !== u.id && f.kind === "mbt") || null;
  const partnerInside41 = !!(partner41 && centre && dist(partner41.x, partner41.y, centre.x, centre.y) <= centre.radius + FP * 4);
  const scoutInside41 = !!(centre && friends.some(f => f.kind === "scout" && dist(f.x, f.y, centre.x, centre.y) <= centre.radius));
  let parked41 = null;
  if (centre) for (const m of ctx.memList) {
    if (m.kind !== "mbt" && m.kind !== "apc") continue;
    if (tickNow - m.last > 250 || m.hpFrac < FP * 0.9 || m.speed >= 2500) continue;
    const dc41 = dist(m.x, m.y, centre.x, centre.y);
    // band scope: a parked MBT beyond gun range of the centre trade is
    // not the closer threat (starter 2084311110: spawn-parked MBTs at
    // dC30-31 pulled both hulls across the map into a 2v2)
    if (dc41 <= centre.radius + FP * 3 || dc41 > centre.radius + FP * 20) continue;
    if (!parked41 || m.hpFrac > parked41.hpFrac) parked41 = m;
  }
  if (s.hunt41Id != null) {
    const cur41 = ctx.memList.find(m => m.id === s.hunt41Id);
    // v42 hunter abort: a hunter worn below 45% against a still-fresh
    // (>80%) target has lost the band trade — break off and let the
    // survive/converge math own the endgame instead of feeding the
    // hull to the parked MBT (b67d g1 mechanism).
    if (!cur41 || tickNow - cur41.last > 500 || cur41.hpFrac < FP * 0.35 || (hpFrac < 0.45 && cur41.hpFrac > FP * 0.8)) s.hunt41Id = null;
    else parked41 = cur41;
  }
  // exactly one designated hunter (the fresher hull; tie -> secondary):
  // both hulls qualifying via partnerInside41 sent the pair hunting
  // together and emptied the centre (starter 2084311110)
  const designated41 = !partner41 || hpFrac > partner41.hp / partner41.maxHp || (hpFrac === partner41.hp / partner41.maxHp && !primary);
  const hunterGate41 = hpFrac >= (s.hunt41Id != null ? 0.3 : 0.55) && designated41;
  // recall: a crippled partner trading solo vs 2+ armour near centre
  // needs the hunter back (e806 g2: partner hp34 died solo t853 while
  // the hunter was still pathing to the parked MBT)
  // v43: recall only when the crippled partner is actually inside
  // contesting — a pairPreserve43 hull parked at the band is safe,
  // and recalling on it permanently blocks hunt41 (c714 g1: v42's
  // dead partner let mbt#6 hunt and win 12254-44; v43's preserved
  // hp18 hull recalled the hunt all game, centre lost 182-824).
  const huntRecall41 = !!(partner41 && partner41.hp / partner41.maxHp < 0.3 && partnerInside41 && ctx.enemyArmourNearCentre >= 2);
  // approach safety: hunt only with a firing lane or a short approach —
  // crossing 40t of blocked lane into a settled band MBT feeds the
  // hunter through the speed gate (starter 2563011894)
  const huntLane41 = parked41 && (distT(u.x, u.y, parked41.x, parked41.y) <= 22 || !lineBlocked(u.x, u.y, parked41.x, parked41.y));
  // v44: no parked-armour hunt when the quarry sits farther from
  // centre than the hunters — the chase vacates the hill and the
  // quarry races back to lock it (starter 2084311110)
  const huntRace44 = false;
  const hunt41 = !!(parked41 && !huntRace44 && !myFlankTask && !soleInside && hunterGate41 && huntLane41 && (partnerInside41 || scoutInside41) && (armourMem40 >= 3 || (aliveArm41.length >= 2 && lead41 > 800)) && !missileAlive41 && !engineer41 && !huntRecall41 && !(centreLeak && ctx.enemyArmourInCentre >= 1 && !partnerInside41));
  if (hunt41) s.hunt41Id = parked41.id;
  // converge counts guns, not just hp: two hulls at 0.7x the lone
  // MBT's hp win the focus-fire trade (starter 3189639203: 120hp pair
  // split by survive41 and died separately vs a 135hp MBT)
  // v43: a sole hull converging at 0.95x loses the volley race
  // on entry damage (starter 3041712678: hp75 vs hp59 point
  // blank, enemy's 3rd shell landed first). Sole converge needs
  // a real margin; the pair keeps the 0.7x two-guns math.
  const converge41 = !!(loneArm41 && !myFlankTask && (myMbtHp41 >= hpOf41(loneArm41) * (friends.filter(f => f.kind === "mbt").length >= 2 ? 0.95 : 1.15) || (friends.filter(f => f.kind === "mbt").length >= 2 && myMbtHp41 >= hpOf41(loneArm41) * 0.7)) && hpFrac >= 0.2);
  let survive41 = !!(loneArmSurv41 && !converge41 && !myFlankTask && lead41 > 1200 && myMbtHp41 < hpOf41(loneArmSurv41) * 1.15);
  if (survive41) s.survive41On = 1;
  else if (s.survive41On && loneArmSurv41 && !converge41 && !myFlankTask && lead41 > 400 && myMbtHp41 < hpOf41(loneArmSurv41) * 1.15) survive41 = true;
  else s.survive41On = 0;
  const huntTgt41 = converge41 ? loneArm41 : (hunt41 ? parked41 : null);
  // v45: converge/hunt target becomes myTarget when the 240t hunt window
  // has aged it out — otherwise the hull parks on the converge point 1t
  // from an unseen armour with no fire logic armed (8cc8 g1: 3000t frozen
  // at 1-2t from hp53 MBT, score frozen, hill_locked loss).
  if (!myTarget && huntTgt41) myTarget = huntTgt41;
  // v49: resupply at <=4 rounds while the partner still has >4 (staggered,
  // centre never fully disarmed), and a dry hull always goes unless it is
  // the sole centre occupier — anyNear blocked the trip for 1000t+ in
  // 9284 g2 while both MBTs sat dry in front of APC#7.
  const partnerAmmo49 = partner41 ? partner41.ammo : 99;
  if (u.ammo >= 0 && !soleInside && (u.ammo === 0 || (u.ammo <= 4 && partnerAmmo49 > 4 && !anyNear))) {
    const arrived = moveToward(u, spawnPt, FP * 1.5, order, {});
    if (arrived) order.throttle = 0;
    return;
  }

  let goal = null, arriveR = FP * 1.2, reverse = false, speedCap = 1;
  // artillery hunt: an MBT (0.175 tiles/tick) runs down artillery (0.10). The secondary
  // hunts the gun while the primary trades; the primary hunts once enemy armour is gone.
  // (v3's arty free-fired from dC35 and decided the trade while both our MBTs sat centre.)
  const artyMem = ctx.artyMemShared || null;
  const enemyArmourAlive = ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 600);
  // v5: contesting a leaking centre with nobody inside beats the artillery hunt
  const huntArty = hpFrac > 0.5 && !soleInside && !myFlankTask && !(centreLeak && !ctx.usInCentre) && (!primary || !enemyArmourAlive) && (artyMem || tickNow - lastShellTick < 400) && !(bal.eN >= 2 && !ctx.supportReady && ctx.supportETA > 70);
  if (huntArty) {
    if (artyMem) {
      moveToward(u, [artyMem.x, artyMem.y], FP * 10, order, {});
    } else if (centre) {
      // no memory: sweep the enemy-side ring where artillery anchors (28-42 from centre)
      const base = angleTo(centre.x, centre.y, enemySpawnPt[0], enemySpawnPt[1]);
      const a = base + Math.round(Math.sin(tickNow / 170) * 0.6 * FULL / (2 * Math.PI));
      const rad = (a / FULL) * 2 * Math.PI;
      moveToward(u, [centre.x + Math.cos(rad) * FP * 34, centre.y + Math.sin(rad) * FP * 34], FP * 6, order, {});
    }
    // weapons handled below via liveTarget
  }
  const dHome = homeOb ? dist(u.x, u.y, homeOb.x, homeOb.y) : 0;
  const dTgt = myTarget ? distT(u.x, u.y, myTarget.x, myTarget.y) : 999;
  const tgtLive = !!(focus && focus.kind !== "drone" && myTarget === focus);
  // v43: no-contact freeze counter (updated every tick so
  // intermittent branch changes cannot stall it).
  if (!tgtLive && myTarget && dTgt <= (partner41 ? 8 : 12)) { if (!s.ncN43) s.ncHp43 = u.hp; s.ncN43 = (s.ncN43 || 0) + 1; } else if (tgtLive) s.ncN43 = 0;
  // v43: sole hull taking blind fire (hp dropping with no live
  // contact = enemy has LOS, we do not) exits the pocket at once
  // instead of waiting out the 120t freeze timer (starter
  // 3041712678: contact lost t1775 at dTgt 9-10, two 25hp hits
  // landed before the timer fired at ~t1970).
  const ncBlindFire43 = !partner41 && (s.ncN43 || 0) >= 15 && u.hp <= (s.ncHp43 || u.hp) - 20;
  const tgtIsArmour = myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc" || myTarget.kind === "missile");

  // v7 entry sync: BOTH MBTs stage pre-open. v6 staged only the primary; the secondary
  // fell into the post-open branch and drove into the radius alone (cd05 g1: secondary
  // entered t404 hp135, died t537 vs MBT+missile+drone; primary entered t759 — 355t gap;
  // g2 gap 562t). Commit is gated on support readiness (see tickInner mbtSupport).
  const commitPhase = centreOpen || tickNow >= centreOpens - 20;
  const bearOff = (primary ? 0 : 0.55) + (s.bearRot || 0) * 0.6;
  const ptAt = (rMul, extra) => {
    const a = homeOb.edgeAng + Math.round(bearOff * FULL / (2 * Math.PI));
    const rad = (a / FULL) * 2 * Math.PI;
    const rr = homeOb.radius * rMul + (extra || 0);
    return [homeOb.x + Math.cos(rad) * rr, homeOb.y + Math.sin(rad) * rr];
  };
  // v33 centre-arrival fix (41bc vs 3xMBT rush): the bearRot watchdog
  // rotated the stage bearing while the MBTs crawled through city
  // corridors pre-open (goal 71,68 -> 68,72 -> 63,72 -> 58,70), each
  // rotation churned the goal tile >3 and forced a repath + full
  // turn; our MBTs reached the centre band at t978/never while the
  // enemy 3-MBT rush parked inside at t325-360. Freeze the stage
  // point per MBT for the pre-open approach so one path is driven
  // to completion; the watchdog rotation resumes post-open.
  let stagePtFor = homeOb ? ptAt(1, FP * 2.5) : null;
  if (homeOb && homeOb === centre && !commitPhase && (MAP.family === "city" || MAP.family === "bridge")) {
    if (!s.stagePt33 || s.stagePt33Home !== homeOb) { s.stagePt33 = stagePtFor; s.stagePt33Home = homeOb; }
    stagePtFor = s.stagePt33;
  } else if (commitPhase) { s.stagePt33 = null; s.stagePt33Home = null; }
  const edgePtFor = homeOb ? ptAt(0.65, 0) : null;
  // v7 watchdog covers staging too (v6's lived in the post-open branch only, so cd05's
  // primary oscillated at a tight stage pocket ~450 ticks with no bearing rotation).
  // Windowed RATE check: a crawl of 2t/220t through a bad corridor is a wrong corridor,
  // not progress (2654435761: squad crawled dC35->12 over 900t, watchdog never fired,
  // then parked BLK at dC12 for 3000t). Far from goal need >=4t/220t; final approach 1.5t.
  if (homeOb) {
    const watchGoal = commitPhase ? edgePtFor : stagePtFor;
    const dWatch = dist(u.x, u.y, watchGoal[0], watchGoal[1]);
    if (dWatch > FP * 3) {
      // fast stall tier: total stall (blocked at spawn pocket) rotates in 60t, not 220t
      // (2710938419: both MBTs BLK at spawn for 300t while hunter set up unopposed)
      if (dWatch > FP * 6) {
        if (s.stallD === undefined) { s.stallD = dWatch; s.stallT = tickNow; }
        else if (tickNow - (s.stallT || 0) > 60) {
          if (s.stallD - dWatch < FP * 1) {
            s.bearRot = ((s.bearRot || 0) + 1) % 4;
            const [wtx, wty] = tileOf(u.x, u.y);
            for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) if (inMap(wtx + dx, wty + dy)) wedgeSet((wty + dy) * W + wtx + dx, tickNow + 800);
            s.path = null; s.lastRepath = -999;
          }
          s.stallT = tickNow; s.stallD = dWatch;
        }
      } else s.stallD = undefined;
      if (s.watchD === undefined) { s.watchD = dWatch; s.watchT = tickNow; }
      else if (tickNow - (s.watchT || 0) > 220) {
        const need = dWatch > FP * 6 ? FP * 4 : FP * 1.5;
        if (s.watchD - dWatch < need) {
          s.bearRot = ((s.bearRot || 0) + 1) % 4;
          const [wtx, wty] = tileOf(u.x, u.y);
          for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) if (inMap(wtx + dx, wty + dy)) wedgeSet((wty + dy) * W + wtx + dx, tickNow + 800);
          s.path = null; s.lastRepath = -999;
        }
        s.watchT = tickNow; s.watchD = dWatch;
      }
    } else { s.watchD = undefined; }
  }
  // v36: local clear-lane hop for HEALTHY MBTs in sustained point-blank
  // lane blocks. 5a97 (v35 live): MBTs at d3-9 from the enemy MBT with
  // laneBlk35 pinned at 80 for 250-640t — the centre forest row puts 4
  // forest tiles on the grazing sight line, advancing along the lane
  // axis never clears it, and the v35 ring is gated to crippled
  // (hp<35%) losing sole MBTs with no missile memory, so healthy MBTs
  // oscillated advance/reverse without firing (2-3 shells/game) while
  // MBT+missile ground them down. A short perpendicular hop (<=7t
  // travel) moves the sight line off the forest row; candidates are
  // verified clear against the actual target and must stay within
  // homeOb radius+3t so the contest/trade position is preserved.
  // Scored by travel distance (nearest verified hop), 30t cache.
  const localHop36 = (tx, ty) => {
    const ck = Math.round(tx / FP) * 1000 + Math.round(ty / FP);
    if (s.hop36 && s.hop36.k === ck && tickNow - s.hop36.t < 30) return s.hop36.v;
    let best = null, bd = 1e9;
    const tryHop = (px, py) => {
      const trav = distT(u.x, u.y, px, py);
      if (trav > 7 || trav < 1.5) return;
      if (homeOb && dist(px, py, homeOb.x, homeOb.y) > homeOb.radius + FP * 3) return;
      const [ptx, pty] = tileOf(px, py);
      if (!passAt(ptx, pty)) return;
      if (lineBlocked(px, py, tx, ty)) return;
      if (friendlyInLane({ id: u.id, x: px, y: py }, tx, ty, friends)) return;
      if (trav < bd) { bd = trav; best = [px, py]; }
    };
    for (const dirn of [1, -1]) for (const hop of [3, 5, 7]) {
      const side = (angleTo(u.x, u.y, tx, ty) + dirn * (FULL / 4)) & (FULL - 1);
      const rad = (side / FULL) * 2 * Math.PI;
      tryHop(u.x + Math.cos(rad) * FP * hop, u.y + Math.sin(rad) * FP * hop);
    }
    for (const off of [0.6, -0.6, 1.2, -1.2]) {
      const a = angleTo(u.x, u.y, tx, ty) + Math.round(off * FULL / (2 * Math.PI));
      const rad = (a / FULL) * 2 * Math.PI;
      tryHop(u.x + Math.cos(rad) * FP * 5, u.y + Math.sin(rad) * FP * 5);
    }
    s.hop36 = { k: ck, t: tickNow, v: best };
    return best;
  };
  const clearLaneTile = (tx, ty, outsideOnly) => {
    const ck44 = (Math.round(tx / FP) * 1000 + Math.round(ty / FP)) * 2 + (outsideOnly ? 1 : 0);
    if (s.clt44 && s.clt44.k === ck44 && tickNow - s.clt44.t < 30) return s.clt44.v;
    let best = null, bd = 1e9;
    for (const t of homeOb.fireTiles) {
      if (outsideOnly && dist(t[0], t[1], homeOb.x, homeOb.y) <= homeOb.radius) continue;
      if (lineBlocked(t[0], t[1], tx, ty)) continue;
      const d = distT(u.x, u.y, t[0], t[1]);
      if (d < bd) { bd = d; best = t; }
    }
    s.clt44 = { k: ck44, t: tickNow, v: best };
    return best;
  };
  // v49 hunt firing tile: clearLaneTile only searches homeOb fire tiles —
  // a flank hunt (9284 g2: both MBTs + scout stacked on APC#7 for 2000t,
  // friendly hulls in every lane, zero kills) needs a verified firing
  // position around the TARGET: shell lane clear AND no friendly hull in
  // the corridor from that tile. Ring 5-9t, 12 bearings, cached 30t.
  const huntLaneTile49 = (tx, ty) => {
    const ck49 = Math.round(tx / FP) * 1000 + Math.round(ty / FP);
    if (s.hlt49 && s.hlt49.k === ck49 && tickNow - s.hlt49.t < 30) return s.hlt49.v;
    let best49 = null, bd49 = 1e9;
    for (let k49 = 0; k49 < 12; k49++) {
      const a49 = (k49 / 12) * 2 * Math.PI;
      for (const r49 of [5, 7, 9]) {
        const cx49 = tx + Math.cos(a49) * FP * r49, cy49 = ty + Math.sin(a49) * FP * r49;
        const [tx49, ty49] = tileOf(cx49, cy49);
        if (!passAt(tx49, ty49)) continue;
        if (!shellLaneClear45(cx49, cy49, tx, ty)) continue;
        if (friendlyInLane({ id: u.id, x: cx49, y: cy49 }, tx, ty, friends)) continue;
        const dd49 = distT(u.x, u.y, cx49, cy49);
        if (dd49 < bd49) { bd49 = dd49; best49 = [cx49, cy49]; }
      }
    }
    s.hlt49 = { k: ck49, t: tickNow, v: best49 };
    return best49;
  };
  // v35: verified clear-lane ring search for sustained lane blocks. 4732 g2:
  // MBT#5's lane to the focus MBT was terrain-blocked 247t; fireTiles (<=10
  // edge tiles, LOS-checked to the objective point, not to the target) and
  // the blind perpendicular hop never produced a firing position, and the
  // disengage oscillation kept it in the blocked spot while missile+MBT
  // ground it down. Ring candidates at 0.7r / r+2.5 (12 bearings) plus
  // perpendicular hops, each verified against the actual target lane.
  const laneScreened44 = (x1, y1, x2, y2) => {
    const dx44 = x2 - x1, dy44 = y2 - y1, L44 = dx44 * dx44 + dy44 * dy44;
    if (L44 <= 0) return false;
    for (const m of ctx.memList) {
      if ((m.kind !== "mbt" && m.kind !== "apc") || tickNow - m.last >= (m.speed < 2500 ? 1200 : 300)) continue;
      if (Math.abs(m.x - x2) < FP && Math.abs(m.y - y2) < FP) continue;
      const tt44 = ((m.x - x1) * dx44 + (m.y - y1) * dy44) / L44;
      if (tt44 <= 0.05 || tt44 >= 0.95) continue;
      const qx44 = x1 + dx44 * tt44, qy44 = y1 + dy44 * tt44;
      if ((m.x - qx44) * (m.x - qx44) + (m.y - qy44) * (m.y - qy44) < FP * FP * 4.84) return true;
    }
    return false;
  };
  // v44 LOS approximation for contact-forcing hops: sim LOS blocks
  // on any ground above the sight line, ruin tiles, and forest
  // range-cut (x0.85 per forest tile) — lineBlocked's shell-lane
  // height margin (+14) misses low-ridge LOS blocks at point blank
  // (brawler 922480359: pair static 6t from the trade, no contact)
  const clearLaneRing35 = (tx, ty) => {
    // cache 30t per target cell (ring search is the v35 perf cost)
    const ck = Math.round(tx / FP) * 1000 + Math.round(ty / FP);
    if (s.ring35 && s.ring35.k === ck && tickNow - s.ring35.t < 30) return s.ring35.v;
    let best = null, bd = 1e9;
    const tryPt = (px, py) => {
      if (lineBlocked(px, py, tx, ty)) return;
      if (friendlyInLane({ id: u.id, x: px, y: py }, tx, ty, friends)) return;
      // v44: enemy hulls screen shots too (hunter 3668339987: missile
      // at hp6 survived 650t behind its MBT on the band lane) — reject
      // points whose lane passes within 2.2t of a fresh armour memory
      for (const m of ctx.memList) {
        if ((m.kind !== "mbt" && m.kind !== "apc") || tickNow - m.last >= (m.speed < 2500 ? 1200 : 300)) continue;
        if (Math.abs(m.x - tx) < FP && Math.abs(m.y - ty) < FP) continue;
        const dx44 = tx - px, dy44 = ty - py, L44 = dx44 * dx44 + dy44 * dy44;
        if (L44 <= 0) continue;
        const tt44 = ((m.x - px) * dx44 + (m.y - py) * dy44) / L44;
        if (tt44 <= 0.05 || tt44 >= 0.95) continue;
        const qx44 = px + dx44 * tt44, qy44 = py + dy44 * tt44;
        if ((m.x - qx44) * (m.x - qx44) + (m.y - qy44) * (m.y - qy44) < FP * FP * 4.84) return;
      }
      // score by distance to TARGET (a firing position, not a nearby
      // parking spot — starter 1549107668: nearest-to-hull ring point
      // delayed the crippled duel's closing volley and flipped it),
      // with travel distance as a mild tie-break.
      const d = distT(px, py, tx, ty) + distT(u.x, u.y, px, py) * 0.35;
      if (d < bd) { bd = d; best = [px, py]; }
    };
    for (let i = 0; i < 12; i++) {
      const rad = (i / 12) * 2 * Math.PI;
      tryPt(homeOb.x + Math.cos(rad) * homeOb.radius * 0.7, homeOb.y + Math.sin(rad) * homeOb.radius * 0.7);
      tryPt(homeOb.x + Math.cos(rad) * (homeOb.radius + FP * 2.5), homeOb.y + Math.sin(rad) * (homeOb.radius + FP * 2.5));
    }
    for (const dirn of [1, -1]) for (const hop of [4, 7]) {
      const side = (angleTo(u.x, u.y, tx, ty) + dirn * (FULL / 4)) & (FULL - 1);
      const rad = (side / FULL) * 2 * Math.PI;
      tryPt(u.x + Math.cos(rad) * FP * hop, u.y + Math.sin(rad) * FP * hop);
    }
    s.ring35 = { k: ck, t: tickNow, v: best };
    return best;
  };
  // pre-open staging cover: a staged MBT in the open eats drone-spotted missile fire
  // for free (2528308669: primary hp94 by t300 before centre opened). Stage on the
  // nearest cover tile to the stage point while a missile memory is fresh.
  const stageGoalFor = () => {
    if (!(ctx.missileMem && tickNow - ctx.missileMem.last < 400)) return stagePtFor;
    if (s.stageGoalCache44 && tickNow - s.stageGoalCache44.t < 30) return s.stageGoalCache44.v;
    let best = null, bd = FP * 9;
    for (const [tx, ty] of coverTiles) {
      const c = tileCentre(tx, ty);
      if (dist(c[0], c[1], homeOb.x, homeOb.y) <= homeOb.radius + FP) continue; // never stage inside
      // staged cover must still see the objective (hunter 2175734977:
      // primary staged LOS-blind NW while the secondary died solo)
      if (!losClear44(c[0], c[1], homeOb.x, homeOb.y, 20)) continue;
      const d = dist(c[0], c[1], stagePtFor[0], stagePtFor[1]);
      if (d < bd) { bd = d; best = c; }
    }
    s.stageGoalCache44 = { t: tickNow, v: best || stagePtFor };
    return s.stageGoalCache44.v;
  };
  // v21: missile memory window 200->400 (hills block ground LOS to the parked
  // missile; memory went stale mid-hunt and the hunt switched off — a861 g2
  // t950-1250 contacts empty with missiles 16t away)
  // v26 B2: parked-missile memory — the 1477 missile kited 20-28t from our
  // MBTs (outside sensor 20, inside its range) unseen t1900-3300; memory
  // pruned at 500t and the 200t hunt window left the hunt targetless while
  // it ground both MBTs down. A missile seen within 1200t stays huntable
  // (no arrival-clear: sensor shadow cleared it falsely at mDist 10 with
  // the missile alive — hills block ground sensors, firing-LOS differs).
  const parkedMissile = ctx.memList.filter(m => m.kind === "missile" && tickNow - m.last < 1200).sort((a, b) => b.last - a.last)[0] || null;
  // v42: blind fire confirms the parked missile is shooting — the
  // droneThreat veto on the parked target must not apply then (a359:
  // drones spotted all game, missileTgt read null for 1600t).
  // Draft gate (house hunter family): v42's window-drop detection
  // arms blind responses in hunter pictures (1 MBT + 1 missile +
  // 1 drone) where v41's read never fired, and the armed responses
  // (scout hunts, far-edge holds, searches) flipped 8 house seeds.
  // Blind responses arm only when the draft is accounted or the
  // picture is pure missile+drone (2+ drones, no armour seen).
  const blindDraftOk42 = ctx.draftOk44;
  const blindActive42 = !!(blindFire && blindDraftOk42 && tickNow - blindFire.tick < 700);
  let missileTgt = (ctx.missileMem && tickNow - ctx.missileMem.last < 200 ? ctx.missileMem : null) || ((droneThreat && !blindActive42 && !s.huntLatch47) ? null : parkedMissile);
  // hunt only once the primary is actually inside (or centre is not bleeding): hunting
  // while the primary waits at the band lets a missile draft set up and score (v7.2
  // hunter regression 72-8 -> 64-16: secondary hunted, primary commit-blocked, centre lost)
  const primaryInside = ctx.mbtPrimary && centre && dist(ctx.mbtPrimary.x, ctx.mbtPrimary.y, centre.x, centre.y) <= centre.radius + FP;
  // v44: partner staging at the rally band counts as centre cover for
  // search/hunt (vs a held 2MBT+missile centre the primary stages out
  // of the lock envelope instead of feeding a solo entry)
  const partnerStaging44 = !!(ctx.mbtPrimary && centre && dist(ctx.mbtPrimary.x, ctx.mbtPrimary.y, centre.x, centre.y) <= centre.radius + FP * 16 && ctx.mbtPrimary.hp / ctx.mbtPrimary.maxHp >= 0.5);
  // v21: primary may hunt when no enemy armour is in memory (armour-free endgame:
  // mochi g1 after t995 the sole MBT could not hunt and died to the missile t1081)
  const armourFree = !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400);
  // v43: sole MBT vs a missile-only picture with a lead — no enemy
  // ground unit can capture, so the centre orbit wins by score;
  // charging the missile memory point feeds the hull to split
  // locks (e8da g2 live: sole hp94 MBT left centre t1300 on an
  // emergency hunt, eliminated t1871 while leading 2540-508).
  const soleMissileEnd43 = !!(centre && armourFree && lead41 > 0 && ctx.enemyArmourInCentre === 0 && !myFlankTask && !friends.some(f => f.id !== u.id && (f.kind === "mbt" || f.kind === "apc")) && !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "scout" || m.kind === "artillery") && tickNow - m.last < 600));
  // v26 B2 support bypass: supportReady read false for the whole 1477 kill
  // window (eta pinned 400, primary reversing at the band, priIn=0) — a
  // primary engaged at the band (within radius+16, centre not leaking) is
  // support enough for the secondary's hunt.
  const primaryBandEngaged = ctx.mbtPrimary && centre && dist(ctx.mbtPrimary.x, ctx.mbtPrimary.y, centre.x, centre.y) <= centre.radius + FP * 16 && !centreLeak;
  // v26 B2/497: wire armourFree — a primary may hunt when no enemy armour
  // is in memory (497 g1: solo MBT hp55 orbited dC13-26 for 1371t while a
  // lone missile held centre; huntMissile required !primary and armourFree
  // was dead code). A missile holding centre is huntable through the leak:
  // driving at it IS the re-contest.
  const missileIsCentreHolder = !!(missileTgt && centre && dist(missileTgt.x, missileTgt.y, centre.x, centre.y) <= centre.radius + FP * 4);
  // v26: B2 widenings scoped to their mechanisms — band bypass only for a
  // parked (stale-memory) target, primary hunt only vs a centre-holding
  // missile (unscoped, they cost a hunter gate game: secondary/primary
  // pulled off the trade vs a fresh missile).
  // Parked hunt only while no drone spots for it: vs hunter the "parked"
  // missile is live behind a drone (seed 2027808452: secondary hunted a
  // 214t-stale memory into MBT+missile fire and died t850).
  const parkedOnly = missileTgt && tickNow - missileTgt.last >= 200 && !droneThreat;
  const missileLive27 = o.contacts.find(c => c.kind === "missile") || null;
  const huntMissile = ((!primary || (armourFree && missileIsCentreHolder)) && (ctx.supportReady || (primaryBandEngaged && parkedOnly) || (armourFree && missileIsCentreHolder)) && (primaryInside || partnerStaging44 || !centreLeak || missileIsCentreHolder) && missileTgt && distT(u.x, u.y, missileTgt.x, missileTgt.y) <= 38 && !(focus && focus.kind === "mbt" && focus.hpFrac < FP * 0.55 && !(missileLive27 && distT(u.x, u.y, missileLive27.x, missileLive27.y) <= 26)) && !(soleMissileEnd43 && !missileIsCentreHolder)) || (!ctx.otherMbtAlive && tickNow - strongSig44Tick < 700 && missileTgt && distT(u.x, u.y, missileTgt.x, missileTgt.y) <= 40 && (hpFrac >= 0.4 || missileLive27));
  // v27: emergency primary hunt + blind search + victim relief. c578/ad11
  // mechanism: the missile parks 20-33t from centre (MBT sensor 20, scout
  // sensor 30 but LOS-blocked or dead), a drone (sensor 36, eye 40) spots
  // for it, and B2 never fires — no memory (c578 g1: zero missile contacts
  // all game), or memory exists but the primary is sole centre holder and
  // the missile is not (c578 g2 t1225+, ad11): huntMissile read 0 while
  // 120hp volleys landed every ~200t and the disengage goal oscillated in
  // the centre pocket. Even with a live contact at 20-30t the lane was
  // LOS-blocked and the hunt movement (dist>22, arriveR 20) never closed
  // to clear it. Emergency scope: centre not leaking, no enemy armour
  // inside it, and either no enemy armour in memory (or only a dying one)
  // — the hunt then replaces a certain elimination, it does not pull the
  // primary off a live armour trade.
  const soleArmour27 = !friends.some(f => f.id !== u.id && (f.kind === "mbt" || f.kind === "apc"));
  const blindActive = blindActive42;
  const enemyArmourWeak27 = !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && m.hpFrac >= FP * 0.25);
  // v42: all live missile memories are range-break threats (split
  // bearings: far edge vs one missile can walk into the other's
  // lock — b43a g2 missiles at dC28/dC33 on split bearings).
  // Defined before emergencyHunt/iSearch, which read its length.
  const threatPts42 = [...seen41.values()].filter(m => m.kind === "missile" && tickNow - m.last < 900 && !presumedDead41(m)).map(m => [m.x, m.y]);
  // v42: draft accounting — seen41 holds every enemy id ever
  // contacted; fewer than 4 means an unaccounted hull may be a
  // second missile (b43a g2: missile#5 unseen until t800 while
  // both hulls hunted missile#6 point-blank inside its envelope).
  const accounted42 = seen41.size >= 4;
  // v42: vs 2+ live missile threats the primary does not leave the
  // centre to hunt (b43a g2: emergency hunt pulled both hulls east
  // into split-bearing lock envelopes and both died; far-edge hold
  // + scout drone-hunt is the posture until one missile remains).
  // Same restriction while the draft is unaccounted.
  const emergencyHunt = !!(primary && missileTgt && centre && !centreLeak && ctx.enemyArmourInCentre === 0 && enemyArmourWeak27 && !soleMissileEnd43 && threatPts42.length <= 1 && accounted42 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 32) && distT(u.x, u.y, missileTgt.x, missileTgt.y) <= 40 && (blindActive || (soleArmour27 && hpFrac < 0.65)));
  // v47 hunt-commitment latch (c76d missile-grind family): the hunt armed
  // on paper but never closed — the goal flipped back to centre-hold on
  // centreLeak flickers, the 700t blind window lapsed mid-grind (t1685)
  // nulling missileTgt under the droneThreat veto, and soleMissileEnd43's
  // orbit captured the hull while drone-spotted homing fire ground it
  // down (orbit does not break a drone-fed lock). Once the grind is
  // confirmed (blind fire or sole-armour hunt vs an armour-weak picture),
  // latch the missile id: the hunt persists past the blind window, the
  // close outranks leak/orbit goal capture, and the drive closes to
  // point-blank instead of stalling at arriveR 8/20. Unlatch on armour
  // contact (trade takes over), real armour leak, missile death/prune,
  // or a worn hull too far to reach the missile before the next volley.
  // Healthy armour unseen in a LOS pocket (hunter 2802362286: enemy
  // MBT hp110 unseen >400t at 11t) must block the latch/search: the
  // weak-armour read (memory <400t) cannot tell dead from hidden.
  // Long-trust sightings of healthy armour (hpFrac>0.35, <900t,
  // <=40t) block; weakened/dead armour memories (c76d: last contact
  // hp41) do not.
  const armourThreat47 = [...seen41.values()].some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 900 && distT(u.x, u.y, m.x, m.y) <= 40 && m.hpFrac > FP * 0.35 && !presumedDead41(m));
  if (s.huntLatch47) {
    const lm47 = ctx.memList.find(m => m.id === s.huntLatch47 && m.kind === "missile");
    if (!lm47 || presumedDead41(lm47) || ctx.enemyArmourInCentre >= 1 || armourThreat47 || o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26) || (hpFrac < 0.22 && distT(u.x, u.y, lm47.x, lm47.y) > 20)) s.huntLatch47 = null;
    else if (!missileTgt) missileTgt = lm47;
  }
  if (!s.huntLatch47 && missileTgt && enemyArmourWeak27 && accounted42 && ctx.enemyArmourInCentre === 0 && !armourThreat47 && ((huntMissile || emergencyHunt) && (blindActive || soleArmour27) && (threatPts42.length <= 1 || soleArmour27) || (soleArmour27 && blindActive && hpFrac >= 0.3))) s.huntLatch47 = missileTgt.id;
  if (!s.huntLatch47 && missileTgt && soleArmour27 && blindHit47 && blindHit47.id === u.id && tickNow - blindHit47.tick < 900 && hpFrac >= 0.3 && ctx.enemyArmourInCentre === 0 && !armourThreat47) s.huntLatch47 = missileTgt.id;
  // v47 blind search (c76d g2: missile never contacted all game —
  // forest-blocked LOS, drone spots over it; no memory exists for any
  // hunt to arm on). Sole armour with a fresh aspect cone and no live
  // armour contact sweeps the cone at 26t radius from the hit point:
  // the missile must stay within 40t to fire and is slower than the
  // hull (3.0 vs 3.5), so the sweep crosses its bearing inside sensor
  // range; contact then arms the latch above.
  const blindSearch47 = !!(soleArmour27 && !missileTgt && !s.huntLatch47 && blindHit47 && blindHit47.id === u.id && tickNow - blindHit47.tick < 900 && ctx.enemyArmourInCentre === 0 && !armourThreat47 && hpFrac >= 0.3 && centre && !myFlankTask && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 30));
  const huntLatchOn47 = !!s.huntLatch47;
  const huntMissile27 = huntMissile || emergencyHunt || huntLatchOn47;
  // blind search point: a parked-missile memory if one exists, else extend
  // the victim->drone ray (the spotter sits between shooter and victim) to
  // 30t from the victim, else the leaking flank, else the enemy-side ring.
  let searchPt = null;
  if (blindActive && !missileTgt && centre) {
    if (parkedMissile) searchPt = [parkedMissile.x, parkedMissile.y];
    else {
      let droneC = null, bd27 = 1e9;
      for (const m of ctx.memList) {
        if (m.kind !== "drone" || tickNow - m.last >= 300) continue;
        const d = distT(blindFire.x, blindFire.y, m.x, m.y);
        if (d < bd27) { bd27 = d; droneC = m; }
      }
      if (droneC && bd27 > 1) {
        const ux = (droneC.x - blindFire.x) / (bd27 * FP), uy = (droneC.y - blindFire.y) / (bd27 * FP);
        searchPt = [clamp(blindFire.x + ux * FP * 30, FP * 4, FP * (W - 5)), clamp(blindFire.y + uy * FP * 30, FP * 4, FP * (H - 5))];
      } else if (ctx.flankLeak) searchPt = [ctx.flankLeak.ob.x, ctx.flankLeak.ob.y];
      else {
        const base = angleTo(centre.x, centre.y, enemySpawnPt[0], enemySpawnPt[1]);
        const a = base + Math.round(Math.sin(tickNow / 170) * 0.6 * FULL / (2 * Math.PI));
        const rad = (a / FULL) * 2 * Math.PI;
        searchPt = [centre.x + Math.cos(rad) * FP * 30, centre.y + Math.sin(rad) * FP * 30];
      }
    }
  }
  const threatPt42 = missileTgt ? [missileTgt.x, missileTgt.y] : searchPt;
  if (!threatPts42.length && threatPt42) threatPts42.push(threatPt42);
  // v42: the searcher must be healthy — a worn hull driving into the
  // lock envelope dies before seeding contact (a359 g2 harness:
  // searcher hp44 died t1129, scout then died holding centre).
  // Draft scope (house hunter 4055616904): the blind search sweep
  // drove the secondary across the map into an unaccounted enemy
  // MBT (memory-stale weak27 read true) and it died, collapsing
  // the trade. Search only when the draft is accounted, or the
  // picture is a pure missile+drone draft (2+ drones seen, no
  // armour ever seen — the a359 shape the search exists for).
  const searchDraftOk42 = accounted42 || ([...seen41.values()].filter(m => m.kind === "drone").length >= 2 && ![...seen41.values()].some(m => m.kind === "mbt" || m.kind === "apc"));
  const iSearch = !!(searchPt && searchDraftOk42 && !myFlankTask && centre && !centreLeak && ctx.enemyArmourInCentre === 0 && enemyArmourWeak27 && !soleMissileEnd43 && hpFrac >= 0.6 && threatPts42.length <= 1 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26) && ((!primary && primaryInside) || (primary && (soleArmour27 || !ctx.otherMbtAlive))));
  // v44 screened search: blind-armed with NO missile target while enemy
  // armour holds centre (77bb shape). iSearch's weak-armour gates block
  // exactly this picture; the secondary sweeps the enemy-side ring to
  // seed contact while the primary holds centre. Drops out on armour
  // contact <=18t (trade branches take over); blindFire's 700t window
  // bounds the sweep.
  // search cover = primary can actually see/fire on the holders
  // (within sensor+margin of a centre armour memory), not merely
  // parked at the rally ring (hunter 2323661502: primary 26t out
  // never fired while the searcher died solo)
  const centreArmMem44 = centre ? ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6) : [];
  const primaryCover44 = !!(primaryInside || (ctx.mbtPrimary && centreArmMem44.some(m => distT(ctx.mbtPrimary.x, ctx.mbtPrimary.y, m.x, m.y) <= (centreArmMem44.length >= 2 ? 34 : 24))));
  // sole-hull search must not abandon a centre with armour memory
  // in it (holder 387276917: LOS-blocked holder memory aged past
  // the 240t target window, sole primary searched the far flank
  // while the holder scored) — pair search with primary cover is
  // the 77bb shape and stays.
  const centreArmMem60044 = centre ? ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 600 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6) : false;
  const searchRole44 = (!primary && ctx.otherMbtAlive && primaryCover44) || (!ctx.otherMbtAlive && !centreArmMem60044);
  const screenedSearch44 = !!((searchPt || missileTgt) && (blindActive || ctx.missileMem || missileTgt) && (!missileTgt || distT(u.x, u.y, missileTgt.x, missileTgt.y) > 38) && searchRole44 && centre && hpFrac >= (missileTgt ? 0.45 : 0.55) && (!myFlankTask || tickNow - strongSig44Tick < 700) && !huntTgt41 && !survive41 && threatPts42.length <= 1 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 10));
  // v44 hoisted posture goals: the movement chain below is post-open
  // only (centre opens t500); pre-open staging must use the same
  // search/staging posture or the pair stages inside the missile
  // envelope for the whole pre-open window (omega seed3)
  const staging44 = !!(primary && (tickNow - strongSig44Tick < 700 || (ctx.missileMem && tickNow - ctx.missileMem.last < 600)) && ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && centre && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6).length >= 2 && ctx.otherMbtAlive && !missileLive27 && !huntMissile && !enemyArmourWeak27 && (o.score[SIDE] - o.score[1 - SIDE]) > -200 && hpFrac >= 0.5 && centre && homeOb === centre && !myFlankTask && !huntTgt41 && !survive41);
  // v44 sole-hull missile lock-break: a sole MBT at <=66hp dies to any
  // homing hit (50/60/66); the lock needs 50t of continuous side
  // vision. During our 80t reload, duck to a cover tile that breaks
  // the missile's LOS instead of sitting static in the envelope
  // (hunter 1788458060s1: hp50 sole hull static t1250-1510, missile
  // launched ~t1504, killed 20t before our finishing shell).
  let lockBreakGoal44 = null;
  if (false && !ctx.otherMbtAlive && u.hp <= 66 && centre) {
    const mPos44 = missileLive27 || missileTgt || (ctx.missileMem && tickNow - ctx.missileMem.last < 400 ? ctx.missileMem : null);
    // re-emerge earlier when the missile is finishable (the next
    // shell ends it; late re-emergence loses the race vs its
    // screening MBT — hunter 3724842645), duck longer vs a healthy
    // missile (hunter 1788458060s0)
    if (mPos44 && u.reload > ((mPos44.hpFrac <= FP * 0.5 && laneScreened44(u.x, u.y, mPos44.x, mPos44.y)) ? 20 : 12) && distT(u.x, u.y, mPos44.x, mPos44.y) <= 42) {
      if (s.lockBreak44 && tickNow - (s.lockBreakT44 || 0) < 20) lockBreakGoal44 = s.lockBreak44;
      else {
        // the lock needs SIDE vision (any enemy unit), so cover must
        // also break the drone's LOS, not just the missile's (hunter
        // 3337565728: drone eye kept the lock alive through cover)
        const droneMem44 = ctx.memList.filter(m => m.kind === "drone" && tickNow - m.last < 600).sort((x, y) => distT(u.x, u.y, x.x, x.y) - distT(u.x, u.y, y.x, y.y))[0] || null;
        const scoutMem44 = ctx.memList.filter(m => m.kind === "scout" && tickNow - m.last < 600).sort((x, y) => distT(u.x, u.y, x.x, x.y) - distT(u.x, u.y, y.x, y.y))[0] || null;
        let best44 = null, bd44 = FP * 13, fb44 = null, fbd44 = FP * 13;
        for (const [tx44, ty44] of coverTiles) {
          const c44 = tileCentre(tx44, ty44);
          const d44 = dist(u.x, u.y, c44[0], c44[1]);
          const mOk44 = !losClear44(mPos44.x, mPos44.y, c44[0], c44[1], 20) || distT(c44[0], c44[1], mPos44.x, mPos44.y) > ((u.hp <= 25 && mPos44.hpFrac <= FP * 0.5) ? 19 : 12);
          if (mOk44 && d44 < fbd44) { fbd44 = d44; fb44 = c44; }
          const dOk44 = (!droneMem44 || !losClear44(droneMem44.x, droneMem44.y, c44[0], c44[1], 40) || distT(c44[0], c44[1], droneMem44.x, droneMem44.y) > 34) && (!scoutMem44 || !losClear44(scoutMem44.x, scoutMem44.y, c44[0], c44[1], 30) || distT(c44[0], c44[1], scoutMem44.x, scoutMem44.y) > 26);
          if (d44 < bd44 && mOk44 && dOk44) { bd44 = d44; best44 = c44; }
        }
        lockBreakGoal44 = best44 || fb44;
        if (!lockBreakGoal44) {
          const lbA44 = Math.atan2(u.y - mPos44.y, u.x - mPos44.x) + Math.PI / 2;
          lockBreakGoal44 = [u.x + Math.cos(lbA44) * FP * 7, u.y + Math.sin(lbA44) * FP * 7];
        }
        s.lockBreak44 = lockBreakGoal44; s.lockBreakT44 = tickNow;
      }
    }
  }
  let searchGoalNow44 = null;
  if (screenedSearch44) {
    const ax44 = angleTo(centre.x, centre.y, enemySpawnPt[0], enemySpawnPt[1]);
    if (s.searchSide44 === undefined || tickNow - (s.searchSideT44 || 0) > 700) {
      const pp44 = (ax44 + FULL / 4) & (FULL - 1);
      const pr44 = (pp44 / FULL) * 2 * Math.PI;
      const px44 = centre.x + Math.cos(pr44) * FP * 14, py44 = centre.y + Math.sin(pr44) * FP * 14;
      s.searchSide44 = dist(u.x, u.y, px44, py44) <= dist(u.x, u.y, centre.x * 2 - px44, centre.y * 2 - py44) ? 1 : -1;
      s.searchSideT44 = tickNow;
    }
    const bfTick44 = blindFire ? blindFire.tick : -1;
    if (s.searchBf44 !== bfTick44) { s.searchBf44 = bfTick44; s.searchSpot44 = false; s.searchGoal44 = null; wedgeClear(); s.navEscalate = 1; s.path = null; s.lastRepath = -999; if (!repathQueue.includes(u.id)) repathQueue.push(u.id); }
    if (!s.searchGoal44 || tickNow >= (s.searchUntil44 || 0) || dist(u.x, u.y, s.searchGoal44[0], s.searchGoal44[1]) < FP * 5) {
      if (!s.searchSpot44 && !missileTgt) {
        let best44 = null, bd44 = 1e18;
        objectives.forEach((ob, i) => { if (i === centreIdx) return; const sp = (ob.spotTiles || [])[0]; if (!sp) return; const d = dist(sp[0], sp[1], enemySpawnPt[0], enemySpawnPt[1]) + dist(u.x, u.y, sp[0], sp[1]) * 0.3; if (d < bd44) { bd44 = d; best44 = sp; } });
        s.searchGoal44 = best44;
        s.searchSpot44 = true;
      }
      if (!s.searchGoal44) {
        if (missileTgt) {
          const cA44 = Math.atan2(centre.y - missileTgt.y, centre.x - missileTgt.x);
          s.searchGoal44 = [missileTgt.x + Math.cos(cA44) * FP * 19, missileTgt.y + Math.sin(cA44) * FP * 19];
        } else {
          const ang44 = (ax44 + s.searchSide44 * Math.round(FULL * 0.05)) & (FULL - 1);
          const rad44 = (ang44 / FULL) * 2 * Math.PI;
          s.searchGoal44 = [centre.x + Math.cos(rad44) * FP * 30, centre.y + Math.sin(rad44) * FP * 30];
        }
      }
      s.searchUntil44 = tickNow + 300;
    }
    searchGoalNow44 = s.searchGoal44;
  }
  // victim relief: the blind-fire victim under half hp falls back to the
  // rally ring (out of the missile's 40t envelope, front armour to the
  // threat) while the partner takes the centre — staying put eats the
  // next volley at ~200t and dies in place (c578 g1 primary t850->1075).
  const iRelieve = !!(false && blindActive && blindFire.id === u.id && hpFrac < 0.5 && ctx.otherMbtAlive && (ctx.supportETA <= 260 || ctx.fArmourNearCentre >= 2));
  // v42 blind far-edge centre hold: a drone-spotted missile parked
  // >24t from centre locks the centre point at up to 40t; holding
  // the far edge of the radius (r*0.8 away from the shooter
  // bearing) pushes the range past 40 and breaks the lock while
  // scoring continues (a359: sat at centre point at 39.7t,
  // eliminated 2644-0). Scoped to no enemy armour in/near centre
  // and no live armour trade — the searcher/hunter keeps its own
  // branches; this is the holder's posture.
  // v42: a missile covered by a live enemy MBT (house hunter
  // 4055616904/3098215336): v42's blind detection arms missile
  // hunts v41 never ran, and the hunter closed point-blank into
  // MBT+missile fire and died, collapsing the centre trade v41
  // won. Covered missiles are band-fired from 28t, never closed.
  const missileCovered42 = !!(missileTgt && ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && distT(missileTgt.x, missileTgt.y, m.x, m.y) <= 30));
  // v42 pair band-focus vs missile(s) with drones spotting: when
  // 2+ missile threats are live (or the draft is unaccounted, so a
  // second missile may cover), closing point-blank feeds both
  // hulls to split-bearing locks (b43a g2: both died at 11-16t
  // from missile#6). Instead both hulls band-fire the target
  // missile from 28t on the centre side (gun range 30, front
  // armour to the threat): the pair's focus fire kills it in
  // ~240t against ~200hp of volley damage across the 320hp pool.
  // Covered single missile (house hunter 147926525): the pair
  // sat on the centre point eating volleys from a missile parked
  // at dC21 (inside the old blindFar42 >24 scope, lock unbreakable
  // by range) while focus fire wasted on a blocked lane — the
  // band advance closes the lane and trades as a pair.
  // v43: band distance 28t sat beyond MBT sensor 20 — with the
  // spotters dead the band hull never gained contact and parked
  // while its partner died (e8da g2 mbt#5 t700-1075). Band at 19t
  // (inside sensor, 3-hit missile kill beats its 2-hit reply) and
  // only with a live missile contact or a friendly spotter alive.
  const bandFocus42 = !!(centre && blindActive && missileTgt && droneThreat && ctx.otherMbtAlive && (threatPts42.length >= 2 || !accounted42) && enemyArmourWeak27 && !centreLeak && ctx.enemyArmourInCentre === 0 && !myFlankTask && !huntTgt41 && !survive41 && (missileLive27 || friends.some(f => f.kind === "scout" || f.kind === "drone")) && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26));
  const blindFar42 = !!(centre && threatPt42 && !bandFocus42 && !myFlankTask && !huntTgt41 && !survive41 && !iSearch && !huntMissile27 && ctx.enemyArmourInCentre === 0 && dist(u.x, u.y, centre.x, centre.y) <= centre.radius + FP * 2 && distT(threatPt42[0], threatPt42[1], centre.x, centre.y) > 24 && (blindActive || (missileTgt && distT(missileTgt.x, missileTgt.y, centre.x, centre.y) > 28)) && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26));
  // v42 sole-MBT missile-survive orbit (house random 2175734977):
  // sole hp34 MBT sat on the centre point with a 10260-0 lead; the
  // missile memory was >1200t stale (no threat bearing for the
  // far-edge hold), the drone re-spotted it, and one volley ended
  // the game at t4561. With the bearing unknown, a continuous
  // perimeter orbit (period ~183t at MBT speed) cycles the range
  // through the 40t lock boundary instead of presenting a static
  // designated target, while scoring continues.
  const droneMem42 = o.contacts.find(c => c.kind === "drone") || [...seen41.values()].filter(m => m.kind === "drone" && tickNow - m.last < 3000).sort((a, b) => b.last - a.last)[0] || null;
  // v43: soleMissileEnd43 widens the orbit to any hp/lead>0 vs a
  // missile-only picture (e8da: hp94/lead2032 read false on the
  // hp<0.5 + unknown-bearing scope and the hull charged instead).
  const soleOrbit42 = !!(centre && soleArmour27 && !huntLatchOn47 && !myFlankTask && !huntTgt41 && !survive41 && ctx.enemyArmourInCentre === 0 && dist(u.x, u.y, centre.x, centre.y) <= centre.radius + FP * 2 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26) && (soleMissileEnd43 || (hpFrac < 0.5 && lead41 > 1500 && !threatPt42 && droneMem42 && [...seen41.values()].some(m => m.kind === "missile" && tickNow - m.last < 6000))));
  // v48 missile-kite (1d7c family): both scouts dead = no anti-air gun
  // left (MBT shells cannot hit air), so trading inside the missile's
  // 40t envelope is a slow elimination even with a 4000+ score lead
  // (live g1: 4852-500 lead, eliminated t2111). The missile (3.0) is
  // slower than the hull (3.5): split to the far flanks and score
  // outside its envelope; it can chase only one scorer and falls
  // behind. Trade only with a real hp margin over the armour in
  // range. Scope: fresh missile memory, no scout alive.
  let kiteMissile48 = null;
  for (const m of seen41.values()) { if (m.kind === "missile" && tickNow - m.last < 900 && !presumedDead41(m) && (!kiteMissile48 || m.last > kiteMissile48.last)) kiteMissile48 = m; }
  const missileKite48 = !!(kiteMissile48 && !friends.some(f => f.kind === "scout") && !huntLatchOn47 && !myFlankTask && distT(u.x, u.y, kiteMissile48.x, kiteMissile48.y) < 48 && myMbtHp41 < 1.3 * Math.max(1, aliveArm41.filter(m => tickNow - m.last < 600).reduce((s2, m) => s2 + hpOf41(m), 0)));

    // v48 worn-lead retreat (ab84 family): entry desync leaves the lead
    // MBT at hp<=0.3 point-blank vs 2+ armour with the partner still
    // closing — committing trades the hull for nothing (ab84 g1 #4
    // hp34@300 vs 3 MBTs, dead @343). Reverse to the partner under
    // smoke (front armour stays on the threat); the pair re-enters
    // together. Entry-phase scope only.
    const retreat48 = !!(partner41 && partner41.alive && tickNow <= 1100 && hpFrac <= 0.3 && !huntTgt41 && o.contacts.filter(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 16).length >= 2 && distT(u.x, u.y, partner41.x, partner41.y) > 12 && distT(u.x, u.y, partner41.x, partner41.y) <= 32);
    if (retreat48 && tickNow - (s.smokeRetreatTick48 || -999) >= 10 && !(o.smokes || []).some(sm48 => distT(u.x, u.y, sm48.x, sm48.y) <= 8)) { order.ability = "smoke"; s.smokeRetreatTick48 = tickNow; }
    if (!retreat48) s.smokeRetreatTick48 = -999;
    // v48 pair regroup (ab84): the healthy partner must not enter solo
    // while the worn lead reverses out — meet the retreating hull and
    // band-fire as a pair instead of feeding a 1v3.
    const partnerHold48 = !!(partner41 && partner41.alive && tickNow <= 1100 && !retreat48 && partner41.hp / partner41.maxHp <= 0.3 && distT(u.x, u.y, partner41.x, partner41.y) > 8 && distT(u.x, u.y, partner41.x, partner41.y) <= 40 && ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && distT(partner41.x, partner41.y, m.x, m.y) <= 18).length >= 2);
  if (homeOb && !commitPhase) {
    // v34 (203f): accumulate the sync wait pre-open too — enemy MBTs parked
    // inside from t246 while our pair rallied at r+14; the wait clock only
    // started at the open (t500), so the paired-entry break fired at t550-650
    // and entry landed t658-782 vs enemy t246/481. The wait's premise (enemy
    // armour threat + support far) is already true pre-open; counting it lets
    // the break fire at the open instead of 60-150t after it.
    if (ctx.enemyArmourNearCentre > 0 && ctx.supportETA > 100 && ctx.otherMbtAlive && dHome > homeOb.radius) { if (!s.commitWaitSince) { s.commitWaitSince = tickNow; s.commitWaitHp = u.hp; s.commitWaitX = u.x; s.commitWaitY = u.y; s.commitWaitPartnerD = partner41 && centre ? dist(partner41.x, partner41.y, centre.x, centre.y) : undefined; } } else if (tickNow < centreOpens - 100) s.commitWaitSince = 0;
    // pre-open: both MBTs stage outside the radius; band-fire armour that shows itself.
    if (retreat48) {
      const ra48 = Math.atan2(u.y - partner41.y, u.x - partner41.x);
      goal = [partner41.x + Math.cos(ra48) * FP * 6, partner41.y + Math.sin(ra48) * FP * 6];
      arriveR = FP * 1.5; reverse = true;
    } else if (partnerHold48) {
      const paH48 = Math.atan2(u.y - partner41.y, u.x - partner41.x);
      goal = [partner41.x + Math.cos(paH48) * FP * 8, partner41.y + Math.sin(paH48) * FP * 8];
      arriveR = FP * 2; speedCap = 0.5;
    } else if (false && partner41 && partner41.alive && tickNow < 1400 && bal.eN >= 2 && myTarget && tgtIsArmour && distT(u.x, u.y, partner41.x, partner41.y) > 12 && distT(partner41.x, partner41.y, centre.x, centre.y) < distT(u.x, u.y, centre.x, centre.y) + 14 && !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && distT(partner41.x, partner41.y, m.x, m.y) <= 24)) {
      // v49 partner-contact sync: I can see 2+ armour, my partner is blind
      // and >12t away — hold the rally ring and band-fire instead of
      // closing into a 1v2 grind (eb5a MBT#1 traded solo t300-500 while
      // MBT#2 had no contact; armourBalance counted his hull, not his gun).
      const eDC49b = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && centre).reduce((mn, m) => Math.min(mn, distT(m.x, m.y, centre.x, centre.y)), 999);
      goal = ptAt(1, FP * Math.min(34, Math.max(14, (eDC49b >= 999 ? 0 : eDC49b) + 26)));
      arriveR = FP * 1.5;
      if (dTgt < 26) reverse = true;
    } else if (staging44) {
      goal = rallyPt; arriveR = FP * 1.5;
    } else if (screenedSearch44) {
      goal = searchGoalNow44; arriveR = FP * 4; speedCap = 0.5;
    } else if (myTarget && !tgtIsArmour && dTgt <= 30 && primary) { // ABLATION L v6 soft chase
      goal = dTgt > 24 ? [myTarget.x, myTarget.y] : stageGoalFor();
      arriveR = FP * 1.5;
    } else {
      goal = stageGoalFor(); arriveR = FP * 1.5;
      // v21: pre-open staging vs 2+ armour with the partner still far: the
      // stage point (r+2.5) is inside enemy gun/missile range and the staged
      // MBT traded stationary there until death (spark-1 g1: MBT#4 hp160->18
      // t300-483 at dC8.4, partner eta 250-400). Stage at the rally ring
      // (r+14) until support closes; centre opens at 500, entry syncs there.
      // hp clause: the missile tiebreak is invisible until it fires (spark-1 g2:
      // missile at 31t never entered memory, eN read 1 while MBT#1 went 119->12
      // at the stage point) — taking fire at the stage point rallies regardless
      // v49: rally ring must sit OUTSIDE enemy gun range of the parked
      // armour — r+14 (dC20) is inside MBT range 30 vs a centre-parked
      // pair (eb5a MBT#1 ground hp110->15 rallying in the open).
      const eDC49 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && centre).reduce((mn, m) => Math.min(mn, distT(m.x, m.y, centre.x, centre.y)), 999);
      const rallyX49 = 14;
      if (myTarget && dTgt <= 30 && ((bal.eN >= 2 && (ctx.supportETA > 150 || missileThreat)) || (hpFrac < 0.85 && bal.eN <= 1 && !droneThreat))) { goal = ptAt(1, FP * rallyX49); if (dTgt < 24 && true) reverse = true; }
      // v28 paired-entry break (pre-open half): when 2+ enemy armour are
      // already INSIDE the centre radius before it opens and both our
      // MBTs are in band, rallying to r+14 only donates the open — the
      // enemy pair scores from tick 500 while our pair's supportETA stays
      // pinned at 400 by mutual reversing (fb68 g2: both MBTs stalled at
      // dC11-20 t300-650, entered sequentially, died 2v1 twice, 0-3608).
      // Stage at the edge point paired instead; the post-open half below
      // lets the drive-in fire at open.
      // v34 (203f g1): only ONE enemy MBT was parked inside pre-open (#7 from
      // t246) with the second at dC13 — the >=2-parked test kept the pair on
      // the r+14 rally ring and donated the open. One parked inside plus a
      // second armour in the band is the same picture one tick later: stage
      // at the edge paired.
      const parkedIn34 = ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && m.speed < 2500 && centre && dist(m.x, m.y, centre.x, centre.y) <= centre.radius).length;
      // Narrowed after house-gate regression: count MBTs only — a 1-MBT+APC
      // holder (3576916120) tripped the armour count and pulled the pair off
      // the productive rally ring into a losing pocket trade. The 203f
      // picture is 2+ MBTs; an APC in the band does not create it.
      const nearIn34 = ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && centre && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 14).length;
      if (((parkedIn34 >= 2) || (parkedIn34 >= 1 && nearIn34 >= 2)) && ctx.fArmourNearCentre >= 2 && tickNow >= centreOpens - 100) { goal = stageGoalFor(); arriveR = FP * 1.5; reverse = false; }
      // v27 pre-open blind relief: the hp<0.85 rally clause above is gated
      // on !droneThreat, but blind missile fire arrives WITH a drone
      // spotter (ad11 g2: primary 125->15 at the stage point t200-450,
      // droneThreat=1 throughout). A blind-fire victim under half hp
      // rallies to r+14 regardless of the drone.
      if (false) { goal = ptAt(1, FP * 14); reverse = true; }
      if (myTarget && tgtIsArmour && dTgt < 13) reverse = true;
      if (myTarget && tgtIsArmour && dTgt <= 34 && lineBlocked(u.x, u.y, myTarget.x, myTarget.y)) {
        const ct = clearLaneTile(myTarget.x, myTarget.y, true);
        if (ct) { goal = ct; arriveR = FP * 1.2; }
      }
    }
  } else if (homeOb) {
    // post-open: home is the objective edge INSIDE the radius (contests while trading).
    // Disengaging from a losing armour trade falls back to a firing tile, but never leaves
    // the radius while we are its only inside unit and it leaks.
    const fireTile = homeOb.fireTiles[0] || edgePtFor;
    const laneBlockedNow = myTarget && lineBlocked(u.x, u.y, myTarget.x, myTarget.y);
    // v36: verified hop point for sustained point-blank blocks,
    // computed once before the goal chain (perf: one search/tick max)
    // v37 (5b17): hop also serves a BAND MBT lane-blocked vs the
    // holder while 2+ armour converge (~5 shells/game otherwise).
    // In-centre duels keep the v36 single-armour scope.
    const hopBand37 = dHome > homeOb.radius + FP * 2;
    const hop36Pt = (myTarget && laneBlockedNow && (s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && centreOpen && dTgt <= 16 && ((bal.eN <= 1 && armourMemN36 <= 1) || hopBand37 || (s.laneBlk35 || 0) >= 65)) ? localHop36(myTarget.x, myTarget.y) : null;
    // v13 centre floor: the sole centre occupier must not chase a far target out
    // of the radius. m_36135186545f g1: MBT#5 (sole inside, hp90) took the
    // forest-paralysis lane chase toward flank holder MBT#3 (30t, lane blocked
    // by centre forest), emptied the w4 centre for 427t, never fired; the cycle
    // repeated for 472t and flipped the game. Targets at/near centre (blind
    // contest, forest stalemate vs a centre holder) keep the v12 chase.
    const floorHold = soleInside && homeOb === centre;
    const tgtFarFromCentre = !!(myTarget && centre && dist(myTarget.x, myTarget.y, centre.x, centre.y) > centre.radius + FP * 10);
    const floorChaseBlocked = floorHold && tgtFarFromCentre;
    // v5 contest aggression: a weakened enemy holder inside a leaking centre gets
    // finished, not band-traded (b584: hp15 holder scored 2800 ticks uncontested)
    let weakHolder = null;
    if (centre && centreLeak) {
      // v8: live contacts only (or <40t memory) — a dead holder's memory entry
      // (hp10, expires at 500t) kept qualifying as weakHolder, parking our MBT at
      // arriveR 7 from the ghost position outside the radius for 300t (1936384585)
      for (const m of ctx.memList) {
        if (tickNow - m.last > 40) continue;
        if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile") continue;
        if (dist(m.x, m.y, centre.x, centre.y) > centre.radius + FP) continue;
        if (m.hpFrac < FP * 0.38 && (!weakHolder || m.hpFrac < weakHolder.hpFrac)) weakHolder = m;
      }
    }
    // v7 commit gate: do not enter the radius alone against visible armour while the
    // other MBT is still far (cd05: solo entrant died in ~130 ticks vs MBT+missile).
    // Hold the band and fire; the centre scout contests scoring meanwhile. Emergency:
    // centre held >120t with nobody inside (or no centre scout) — commit anyway.
    const enemyArmourThreat = ctx.enemyArmourNearCentre > 0 || (myTarget && tgtIsArmour && dTgt <= 34);
    const leakEmergency = !!(centreLeak && !ctx.usInCentre && homeOb === centre && ((centreHeldSince >= 0 && tickNow - centreHeldSince > 60) || !ctx.centreDuty));
    // v8: the leak emergency must not commit a solo MBT into 2+ healthy armour while
    // support is 400t away and a scout can contest instead (2563011894: v8's faster
    // nav committed MBT#2 solo at t~700 vs two closing MBTs, died t1339, eliminated
    // while ahead 3072-184). Commit solo only vs <=1 armour, with no scout to
    // contest, with support reasonably close, or after a long uncontested bleed.
    // armour that can join the centre fight within ~200t counts as threat, not just
    // armour already within 34t of us (2563011894: second enemy MBT sat at dC36 —
    // outside bal.eN — and closed while our solo entrant traded)
    let commitThreatN = 0;
    if (centre) for (const m of ctx.memList) {
      if (tickNow - m.last > 320) continue;
      if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile") continue;
      if (dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 34) commitThreatN++;
    }
    const leakEmergencyCommit = leakEmergency && (commitThreatN <= 1 || !ctx.centreDuty || ctx.supportETA <= 260 || ctx.centreEmptyDur > 400);
    // v8: sync threshold tightens vs 2+ armour — supportETA 150 still leaves a ~120t
    // solo window against two guns, which is a death sentence (1936384585: primary
    // drove in on eta~150, died t660 in the 1v2, solo secondary lost the hp race).
    // 100 (not 60): at 60 the pair waited out the brawler/hunter setup window and
    // entered ~200t late into a prepared trade (774553834, 2654435761 flips)
    const syncEta = commitThreatN >= 2 ? 100 : 170;
    // time-box the sync wait: after 180t blocked, commit anyway — a missile draft
    // finishes setting up while we wait, and the trade only gets worse
    // v45 entry-sync lag gate (3257 g1: lead MBT entered at dC19 while the
    // partner was at dC30; ETA read ready but the partner needed 300t of
    // terrain pathing to reach a firing position and the lead died solo).
    // Partner >8t behind the lead toward centre vs 2+ armour = wait at band.
    const lag45 = (partner41 && centre && ctx.otherMbtAlive) ? (distT(partner41.x, partner41.y, centre.x, centre.y) - distT(u.x, u.y, centre.x, centre.y)) : 0;
    const lagBlock45 = lag45 > 8 && commitThreatN >= 2 && dHome > homeOb.radius + FP * 10 && !(s.commitWaitSince && tickNow - s.commitWaitSince > 240);
    if (enemyArmourThreat && (ctx.supportETA > syncEta || lagBlock45) && ctx.otherMbtAlive && dHome > homeOb.radius) { if (!s.commitWaitSince) { s.commitWaitSince = tickNow; s.commitWaitHp = u.hp; s.commitWaitX = u.x; s.commitWaitY = u.y; s.commitWaitPartnerD = partner41 && centre ? dist(partner41.x, partner41.y, centre.x, centre.y) : undefined; } } else if (dHome <= homeOb.radius || (ctx.supportETA <= 70 && !lagBlock45) || !ctx.otherMbtAlive) s.commitWaitSince = 0;
    // v25 stall breaker (67b2 g2, v24 debut vs 3-MBT draft): at centre-open
    // both MBTs regrouped simultaneously — each reversing to the rally ring,
    // closing rate ~0, supportETA pinned at the 400 cap both ways — while the
    // front MBT reversed in place at dC12 under 2v1 fire and died t679
    // (hp160->20, t500-600) never contesting. centreLeak=0 (centre vacant,
    // enemy band-trading outside the radius), so v24's leak-emergency regroup
    // exemption never engaged, and the commitBlocked time-box escape needs
    // centreEmptyDur>400 (leak-only counter) or eta<=160 — neither can occur
    // in a mutual stall. The rally's premise (support far away) is false when
    // both friendly armour already sit in the centre band: the paired entry
    // regroup exists to produce is available now, and reversing only donates
    // hp. Break the stall once the sync wait has run 45t with the centre
    // vacant and both armour in band: regroup and the commit gate yield, the
    // drive-in fires paired. Scoped to centreVacant (state empty) — entering
    // an enemy-HELD centre early is the holder-seed trap v24's emptyDur>150
    // clause guards; a vacant centre vs band armour is a race the pair wins.
    // The pairHurt clause keeps the designed rally when nobody is taking
    // fire yet (holder seed 2710938419: both MBTs at full hp, rally ring
    // safe, partner still arriving — breaking there drove the pair into
    // holder's prepared band trade and flipped a v24 WIN to a loss; the
    // lethal stall is specifically reversing inside weapon range while
    // damage is already flowing, 67b2 hp160->20 in 100t). The !centreLeak
    // && eAC===0 scope keeps the breaker off leak-flicker entries: on
    // 2710938419 the centre state flickered empty at t925 while enemy
    // armour sat at the centre edge (leak=1, eAC=1); the break drove the
    // secondary in early, regroup then reversed it back out of the radius
    // it had just won, and it died — v24's later, leak-gated entry won.
    // The 67b2 stall is the vacant-centre signature: no leak, no enemy
    // armour inside the radius, both MBTs band-trading outside it. The
    // supportETA>150 clause keeps the breaker off windows where support is
    // genuinely closing (hunter seed 2710938419: eta 102 with the partner
    // 50t out — the wait had accumulated in an earlier blocked window, and
    // breaking drove a hp0.15 MBT into an MBT+missile band trade it lost;
    // the mutual stall pins eta at the 400 cap because neither MBT closes).
    const stallBreak = !!(ctx.centreVacant && !centreLeak && ctx.enemyArmourInCentre === 0 && ctx.fArmourNearCentre >= 2 && ctx.supportETA > 150 && s.commitWaitSince && tickNow - s.commitWaitSince > 45 && friends.some(f => (f.kind === "mbt" || f.kind === "apc") && f.hp / f.maxHp < 0.95));
    // v28 paired-entry break (post-open half): the stallBreak above is
    // scoped to a VACANT centre; fb68 g2's centre was enemy-occupied by
    // 2 MBTs from before the open, so regroup+commitBlocked stalled the
    // pair outside while the centre scored 4/tick and both scouts died
    // contesting alone. When 2+ enemy armour sit inside the radius, both
    // our MBTs are in band, and the sync wait has run 60t+ inside the
    // open window, the paired drive-in fires: waiting cannot improve
    // the trade (the holder-seed protection is the open-window scope —
    // post-open occupied-centre entries still wait for emptyDur).
    const enemyMbtInCentre28 = centre ? ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && m.speed < 2500 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius).length : 0;
    // v29: vs a 3-MBT rush (e975) the 60t sync wait lets the mass kill
    // the contesting scout and entrench before the pair drives in;
    // waiting cannot improve a 2v3 band trade either — break at 20t
    // when 3+ enemy MBTs are parked inside so the pair + scout contest
    // the open together.
    // v34 (203f g2): the parked-only count flickered at 1 until t650 (enemy
    // #2 inside from t481 but orbiting, speed>=2500) while the wait ran to
    // 170 — an MBT hull inside the radius anchors the trade whether or not
    // it is parked. Count inside MBTs without the speed gate for the break.
    // Narrowed after house-gate regression: MBTs only (a 1-MBT+APC holder
    // tripped the armour count and the pair entered into a losing pocket
    // trade, holder 2084311110), and the wait stays 60 — the pre-open wait
    // accumulation above already gives the 203f stall a >200t clock by the
    // open, so the 30t healthy-pair shortcut only fired in non-stall games.
    const enemyMbtInCentre34 = centre ? ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP).length : 0;
    const pairedWait29 = enemyMbtInCentre28 >= 3 ? 20 : 60;
    // v30: f199 — a parked MBT+missile pair at centre never trips the
    // MBT-only count, so the pair never drives in together: each MBT
    // band-waits alone, MBT#1 bleeds 160->28 in missile range at
    // dC17.5 (t400-650), MBT#2 commits solo at t700 after #1 dies.
    // Count parked armour of any kind in the centre band (missile
    // parked just outside the radius still anchors the trade).
    // the parked-pair break is for the MBT+missile anchor (f199):
    // two MBTs parked in the band are a band trade, and breaking
    // there commits our MBT solo into the pair (brawler
    // 2950288811 s1: MBT#5 entered dC4 and died).
    const parkedPair30 = ctx.parkedPair30;
    const pairedEntryBreak = !!(commitThreatN >= 2 && (enemyMbtInCentre28 >= 2 || enemyMbtInCentre34 >= 2 || parkedPair30) && ctx.fArmourNearCentre >= 2 && s.commitWaitSince && tickNow - s.commitWaitSince > pairedWait29 && tickNow < centreOpens + 400);
    // v37 (5b17): ONE MBT holds centre, rest on flanks (dC~29: inside
    // commitThreat radius+34, outside radius+16 band). v36 entry paths
    // need 2+ INSIDE or empty centre, so regroup+commitBlocked stalled
    // the pair 1200t at dC15-25 scoring 0 while the lone holder
    // survived hp4/hp51. The 2v1 inside is winnable now. Scope: holder
    // alone in band (house 1MBT+APC pocket keeps its wait), ring
    // reinforcements present, no missile in ring, pair in band, wait>45t.
    let bandArmour37 = 0, missileRing37 = false;
    if (centre) for (const m of ctx.memList) {
      if (tickNow - m.last >= 200) continue;
      const d37 = dist(m.x, m.y, centre.x, centre.y);
      if ((m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && d37 <= centre.radius + FP * 16) bandArmour37++;
      if (m.kind === "missile" && d37 <= centre.radius + FP * 34) missileRing37 = true;
    }
    const splitEntry37 = !!(commitThreatN >= 2 && enemyMbtInCentre34 === 1 && bandArmour37 === 1 && !missileRing37 && ctx.fArmourNearCentre >= 2 && s.commitWaitSince && tickNow - s.commitWaitSince > 45 && tickNow < centreOpens + 600);
    // v38 (e714 g1): 1 MBT inside + 2nd MBT in band — pEB needs 2+ inside,
    // split37 needs band==1; neither fired, #5 entered solo and died.
    // v37 (5b17 g2): a lone scout contesting inside made usInCentre
    // true and blocked drive-in while pEB fired from t580; MBT#2 died
    // ganged at dH17. Scout contest != armour presence.
    const fMbtInside37 = !!(centre && friends.some(f => f.id !== u.id && f.kind === "mbt" && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP));
    // Scope (brawler 3724842645s0 flipped unscoped): mutual stall only
    // — partner also sync-waiting. Partner merely closing keeps the
    // v36 sync entry (v8 solo-window lesson).
    const partnerWait37 = friends.some(f => f.id !== u.id && f.kind === "mbt" && (unitState.get(f.id)?.commitWaitSince || 0) > 0);
    // v40 (c4ecc/dec876): partner MBT already INSIDE centre trading solo
    // while this MBT band-stages at r+9 (commitBlocked: supportETA reads
    // the inside partner as non-closing, so the sync gate never opens;
    // the drive-in branch's !usInCentre clause also blocks). The lead
    // ate the 1v1 trade alone (c4ecc mbt#4 160->59 by t600, partner
    // hp160 parked at d9) and the flank MBTs converged on the weakened
    // pair. Join the inside partner when it is trading (hp<0.95), this
    // hull is healthy and in band, and <=2 enemy armour are inside:
    // 2v1/2v2 inside beats a solo trade + a spectator.
    // partner band-engaged (radius+4, v33 flicker lesson — the inside
    // partner orbits dC6-8); threat scope via 1200t armour memory too
    // (roaming flank MBTs drop out of the 320t commitThreat window).
    // Scope (house-gate bisect): missile/engineer/APC-pocket pictures
    // keep the v39 band sync — joining there drives into the missile
    // band-kill window (hunter 147926525) or the repair pocket
    // (holder 3337565728). Pure-MBT split pictures join.
    const join40 = !!(centre && dHome > centre.radius && dHome <= centre.radius + FP * 16 && hpFrac >= 0.7 && (commitThreatN >= 2 || armourMem40 >= 3) && ctx.enemyArmourInCentre <= 2 && !ctx.memList.some(m => (m.kind === "missile" || m.kind === "engineer") && tickNow - m.last < 400) && !ctx.memList.some(m => m.kind === "apc" && tickNow - m.last < 400 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 16) && friends.some(f => f.id !== u.id && f.kind === "mbt" && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 4 && f.hp / f.maxHp < 0.95));
    // v30: bleeding while sync-waiting in missile range is worse than
    // committing — if this MBT has lost 30+ hp during the wait and
    // support is within 300t, break the block and drive in (f199
    // MBT#1 sat thr0 at dC19 losing 41hp per 50t). Scoped to missile
    // threat: MBT-vs-MBT band damage during the wait is a mutual
    // trade where waiting is correct (starter 1936384585 s1: the
    // unscoped break drove MBT#5 solo into a pair and flipped a WIN).
    // Also scoped to bleeding IN PLACE (moved <4t during the wait):
    // damage taken while advancing to the band is approach damage,
    // and breaking there drives the MBT solo into MBT+missile
    // (hunter 2084311110 s0). And only on a LONG wait
    // (supportETA>160): short waits resolve via normal sync, and
    // breaking early drives both MBTs into the centre against
    // MBT+missile+drone instead of band-killing the missile first
    // (hunter 147926525 s1). v30m: also require a LONG wait (>100t)
    // from the FAR band (dHome > radius+8): scr368 g1's MBT#1 bled
    // 160->43 in 25t at dC9.7 with support closing (eta 200->35);
    // breaking there fed both MBTs sequentially into MBT+missile
    // (elim @1239) where v29's sync entry won the hill. The f199
    // waiter sat 250t at dC17.5 — far-band, long-wait — and still
    // breaks.
    const fireBreak30 = !!(dHome > homeOb.radius + FP * 8 && s.commitWaitSince && tickNow - s.commitWaitSince > 100 && s.commitWaitHp !== undefined && u.hp <= s.commitWaitHp - 30 && ctx.supportETA > 160 && ctx.supportETA <= 300 && (ctx.missileThreat || (ctx.missileMem && tickNow - ctx.missileMem.last < 200)) && s.commitWaitX !== undefined && (u.x - s.commitWaitX) * (u.x - s.commitWaitX) + (u.y - s.commitWaitY) * (u.y - s.commitWaitY) < (FP * 4) * (FP * 4));
    // v44: time-box escape only when the partner actually closed during
    // the wait (live c0ce: partner nav-stalled, escape committed the
    // primary solo into a 3-armour centre and it died before support)
    const partnerClosing44 = !!(partner41 && centre && s.commitWaitPartnerD !== undefined && dist(partner41.x, partner41.y, centre.x, centre.y) < s.commitWaitPartnerD - FP * 4);
    const commitBlocked = enemyArmourThreat && (ctx.supportETA > syncEta || lagBlock45) && ctx.otherMbtAlive && !leakEmergencyCommit && !ctx.scoreFrozen && dHome > homeOb.radius && !stallBreak && !pairedEntryBreak && !splitEntry37 && !fireBreak30 && !pair31Sync && !(s.commitWaitSince && tickNow - s.commitWaitSince > 120 && (commitThreatN <= 1 || ctx.supportETA <= 160 || !ctx.centreDuty || ctx.centreEmptyDur > 400) && (partnerClosing44 || tickNow - s.commitWaitSince > 240 || ctx.supportETA <= 160 || ctx.centreEmptyDur > 400));
    // v7 regroup: alone vs 2+ armour (missile counts) with support >150t away — rally
    // back toward support and re-enter together, instead of v6's hp<0.8-gated fire-tile
    // fallback that stayed inside enemy weapon range and traded to death. Rally point
    // is 14t outside the radius: stagePt (2.5t out) is still point-blank for a holder.
    const rallyPt = ptAt(1, FP * 14);
    const crippled = hpFrac < 0.25 && bal.eN >= 1 && !desperate;
    // v8: a crippled MBT that is the ONLY friendly armour left must contest a leaking
    // centre instead of regrouping — f99 g2's hp35 MBT rallied at a lane-blocked point
    // for 3000t firing 0 shells while centre scored 4/tick. Preserving 35hp that
    // scores nothing loses to contesting at the edge (stops the bleed, trades shells).
    const soleArmour = !friends.some(f => f.id !== u.id && (f.kind === "mbt" || f.kind === "apc"));
    let holderWeak = false;
    if (centre) for (const m of ctx.memList) {
      if (tickNow - m.last > 200) continue;
      if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile") continue;
      if (dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP && m.hpFrac < FP * 0.6) holderWeak = true;
    }
    // contest only when the crippled hull can plausibly stop the bleed for a while:
    // vs 2+ healthy armour with no scout to share the contest and a score lead to
    // protect, entering just donates the elimination (1309757276) — band-fire from
    // the edge instead (crippledBand below). Behind on score, contest anyway: the
    // bleed loses the game regardless.
    const myLead = o.score[SIDE] - o.score[1 - SIDE];
    const crippledContest = crippled && soleArmour && centreLeak && homeOb === centre && (bal.eN <= 1 || holderWeak || friends.some(f => f.kind === "scout") || myLead < 0);
    // v39 (4fac g2): centre contested by our scout (not leaking) left the
    // sole crippled MBT in regroup — it rallied at r+14 lane-blocked for
    // 3000t, 1 shell hit in 18 fired, while the flank bled 2/tick to a
    // hill-lock loss. A scout-carried contest + enemy armour inside +
    // score deficit is the crippledBand picture (band-fire with a clear
    // lane), not a rally: preserving 20hp that never fires loses anyway.
    const scoutContest39 = !!(centre && ctx.enemyArmourInCentre >= 1 && myLead < 0 && friends.some(f => f.kind === "scout" && dist(f.x, f.y, centre.x, centre.y) <= centre.radius));
    const crippledBand = crippled && soleArmour && (centreLeak || scoutContest39) && homeOb === centre && !crippledContest;
    // v43: a crippled hull with a healthy partner holding inside
    // rotates to the band and keeps firing instead of feeding the
    // trade (b207: hp18 hull brawled t450-1303, pair died
    // sequentially while leading 2614-0; 5054 g2 hp28 hull died
    // in place t2524). crippledBand above is sole-armour only.
    // v43b: no preservation vs a repairing engineer — the solo
    // partner trade loses to repair throughput (holder flips:
    // partner died 1v1 vs the repaired MBT while the preserved
    // hull sat at the band; pair dps was the kill).
    // v43b: preservation only when the band actually has a
    // clear firing lane — a preserved hull that cannot shoot
    // just removes pair dps (hunter flips: partner died solo
    // while the preserved hull sat lane-blocked at the band).
        // v43b: no preservation vs a live missile picture — the
    // partner then faces MBT+missile 1v2 and dies (hunter
    // 3724842645); the crippled hull's guns stay in the trade.
    const pairPreserve43 = hpFrac < 0.3 && partner41 && partner41.hp / partner41.maxHp > 0.5 && distT(u.x, u.y, partner41.x, partner41.y) <= 30 && partnerInside41 && homeOb === centre && myLead >= -200 && !huntTgt41 && !survive41 && !engineer41 && !missileThreat && !ctx.missileMem && myTarget && clearLaneTile(myTarget.x, myTarget.y, true);
    // v24: regroup must yield to a leak-emergency commit once the centre has
    // sat uncontested under that emergency. m_88c9c5df4a3b (v23 public debut,
    // 0-2 vs rezz-armor): both scouts dead, centre held by 2 MBTs,
    // leakEmergencyCommit=1 — but regroup precedes drive-in in this chain and
    // bal.eN flickered 1<->2 as the second enemy MBT crossed the balance range,
    // toggling regroup on/off; each regroup episode reversed the primary to the
    // rally ring (goals at ring distance ~20 rotating), undoing drive-in
    // progress, while supportETA stayed pinned at 400 (partner flank-tasked /
    // also oscillating, closing rate ~0). Net: ~300t parked at dC11-18, score
    // frozen 89/65, centre bled uncontested. The emptyDur>150 clause keeps the
    // designed rally-then-paired-entry while a contest is recent (house holder
    // seed 3189639203: immediate exemption entered an occupied APC+MBT+engineer
    // centre at t700 and lost the repair-backed trade; v23's wait won when the
    // holder vacated ~t850 — emptyDur crosses 150 at ~t825, so the exemption
    // still commits into the vacating centre there, and in 88c9 it commits
    // ~300t earlier than the recorded t1152 entry).
    // v43: a crippled preserved partner never provides timely
    // support — a FRESH hull regrouping to wait for it donates
    // the centre (c714 g1: mbt#6 rallied to r+14 from t650 while
    // hp160, centre lost; v42's dead partner made it hold and
    // hunt). A worn hull still rallies (starter 56502658: hp110
    // hull held solo 1v2 point-blank and died; v42's rally won).
    const regroup = (((bal.eN >= 2 && ctx.supportETA > 150 && hpFrac > 0.35 && !(soleInside && centreLeak && hpFrac >= 0.3)) || crippled) && !(partner41 && partner41.hp / partner41.maxHp < 0.3 && hpFrac >= 0.85)) && !crippledContest && !crippledBand && !(leakEmergencyCommit && ctx.centreEmptyDur > 150) && !stallBreak && !pairedEntryBreak && !splitEntry37 && !fireBreak30 && !join40 && !pair31Sync && !iSearch && !screenedSearch44 && !iRelieve && !emergencyHunt && !huntTgt41 && !survive41;
    // v8: an MBT already in the edge band must drive in against a lone or weakened
    // holder — orbiting at dC8-9 scores 0 while the holder scores 4/tick (efa g2
    // pattern). The commit gate still protects against 2+ healthy armour.
    const edgeEnter = centreLeak && !ctx.usInCentre && homeOb === centre && dHome <= homeOb.radius + FP * 3.5 && ctx.enemyArmourInCentre >= 1 && (bal.eN <= 1 || holderWeak);
    // v48 lane-seek precompute: hop goal only when the rescue hop is
    // actually taken — the branch must not capture the goal chain on
    // stall alone (its no-hop goal overrides broke orbit trades in
    // 9adc g1 / cb83 g2 score races).
    let hopGoal48 = null, hopArrive48 = FP * 1;
    if (partner41 && partner41.alive && !ctx.missileThreat && !huntMissile27 && !emergencyHunt && (s.laneStall48 || 0) >= 35 && (hpFrac >= 0.5 || partner41.reload > 30) && (tickNow > 1100 || partner41.hp / partner41.maxHp <= 0.5)) {
      const nearArm48 = o.contacts.filter(c => c.kind === "mbt" || c.kind === "apc").sort((x, y) => distT(u.x, u.y, x.x, x.y) - distT(u.x, u.y, y.x, y.y))[0];
      if (nearArm48 && distT(u.x, u.y, nearArm48.x, nearArm48.y) <= 16) {
        const partnerTrading48 = (distT(partner41.x, partner41.y, nearArm48.x, nearArm48.y) <= 14 || partner41.reload > 30) && (partnerInside41 || distT(partner41.x, partner41.y, nearArm48.x, nearArm48.y) <= 14);
        let armMemN48b = 0; for (const m of ctx.memList) { if ((m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 600) armMemN48b++; }
        const partnerOut48 = (o.contacts.filter(c => (c.kind === "mbt" || c.kind === "apc") && distT(partner41.x, partner41.y, c.x, c.y) <= 20).length >= 2 && armMemN48b >= 3) || (partner41.hpFrac / FP) <= 0.35;
        if (!partnerTrading48 || !partnerOut48) {
          // entry drive-in: stall outside the objective band means the
          // approach geometry itself is lane-blocked — closing on the
          // armour point-blank unblocks it (daf1 g2). Inside the band
          // (orbit trade) the same drive-in broke score races
          // (9adc/cb83), so it is band-exterior only.
          if (tickNow <= 1000 && ((s.laneStall48 || 0) <= 80 || s.driveIn48) && homeOb && homeOb === centre && dist(u.x, u.y, homeOb.x, homeOb.y) > homeOb.radius + FP * 2) { hopGoal48 = [nearArm48.x, nearArm48.y]; hopArrive48 = FP * 3.5; s.driveIn48 = 1; }
          if ((s.laneStall48 || 0) === 0) s.driveIn48 = 0;
        }
        if (partnerTrading48 && partnerOut48 && armMemN48b >= 3 && partner41.hp / partner41.maxHp >= 0.15) {
          const partnerHolds48 = homeOb && dist(partner41.x, partner41.y, homeOb.x, homeOb.y) <= homeOb.radius;
          let lsGoal48 = null, lsBd48 = 1e9;
          if (s.laneGoal48 && tickNow - (s.laneGoalTick48 || 0) < 40 && s.laneGoalTgt48 === nearArm48.id) { lsGoal48 = s.laneGoal48; lsBd48 = 0; }
          for (let k48 = 0; lsBd48 > FP * 3.5 && k48 < 12; k48++) {
            const a48 = (k48 / 12) * 2 * Math.PI;
            for (const r48 of [3, 6, 10]) {
              const cx48 = u.x + Math.cos(a48) * FP * r48, cy48 = u.y + Math.sin(a48) * FP * r48;
              const [ctx48, cty48] = tileOf(cx48, cy48);
              if (!passAt(ctx48, cty48)) continue;
              if (!partnerHolds48 && homeOb && dist(cx48, cy48, homeOb.x, homeOb.y) > homeOb.radius + FP * 2) continue;
              if (!shellLaneClear45(cx48, cy48, nearArm48.x, nearArm48.y)) continue;
              if (friendlyInLane({ id: u.id, x: cx48, y: cy48 }, nearArm48.x, nearArm48.y, friends)) continue;
              const dd48 = dist(u.x, u.y, cx48, cy48) + dist(cx48, cy48, partner41.x, partner41.y) * 0.25;
              if (dd48 < lsBd48) { lsBd48 = dd48; lsGoal48 = [cx48, cy48]; }
            }
          }
          if (lsGoal48) { s.laneGoal48 = lsGoal48; s.laneGoalTick48 = tickNow; s.laneGoalTgt48 = nearArm48.id; hopGoal48 = lsGoal48; }
          // no ring tile: stay in the trade (brawler 1401181143: the
          // partner-approach fallback captured the goal chain for 8t
          // while the partner died, donating the volley race)
        }
      }
      if ((s.laneStall48 || 0) >= 110) s.laneStall48 = 0;
    }
    if (myFlankTask) {
      // v34 (203f): waypoint-capture orbit on the flank approach — the tasked
      // MBT crawled around waypoint (77,52) at 1.4t for 125t+ (capture radius
      // 0.8 vs MBT turn radius 3.4, the 41bc nav family; partialN stayed 0 so
      // no escalation fired). If the path index has not advanced for 60t while
      // still outside the radius, skip the waypoint (next tile is 1t further
      // along the same corridor) and escalate the search if the path ends.
      // Escalated searches are the expensive ticks (house perf p99 0.836 vs
      // v33 0.789): a duelling flank MBT barely moves and would re-escalate
      // every 75t. One escalated search per 250t per unit; between them the
      // cheap path reset still applies.
      const flkEscOk34 = tickNow - (s.flkEsc34 || -999) > 250;
      if (dHome > homeOb.radius && s.path && s.pi < s.path.length) {
        if (s.flkPi34 !== s.pi) { s.flkPi34 = s.pi; s.flkPiSince34 = tickNow; }
        else if (tickNow - (s.flkPiSince34 || 0) > 60) {
          s.pi++; s.flkPi34 = s.pi; s.flkPiSince34 = tickNow;
          if (s.pi >= s.path.length) { if (flkEscOk34) { s.navEscalate = 1; s.escMinNext = 0; s.flkEsc34 = tickNow; } s.path = null; s.lastRepath = -999; }
        }
      } else { s.flkPi34 = -1; s.flkPiSince34 = tickNow; }
      // v34: position-stuck backstop — repath churn resets pi before the skip
      // timer accumulates (203f: pi cycled 1/21->2/0->1/21 while the hull sat
      // at (78,51) for 200t+ against the holder-blocked corridor mouth). If
      // the hull has moved <2t in 75t outside the radius, force the midClear
      // escalated search so A* re-threads the approach.
      if (dHome > homeOb.radius) {
        if (!s.flkPos34 || dist(u.x, u.y, s.flkPos34[0], s.flkPos34[1]) > FP * 2) { s.flkPos34 = [u.x, u.y]; s.flkPosSince34 = tickNow; }
        else if (tickNow - (s.flkPosSince34 || 0) > 75) { if (flkEscOk34) { s.navEscalate = 1; s.escMinNext = 0; s.flkEsc34 = tickNow; } s.path = null; s.lastRepath = -999; s.flkPos34 = [u.x, u.y]; s.flkPosSince34 = tickNow; }
      } else { s.flkPos34 = null; s.flkPosSince34 = tickNow; }
      // v9 flank contest: drive INTO the flank radius and kill the holder — the
      // commit gate / regroup / band-trade branches below are centre logic and
      // must not park this MBT outside the flank radius (8499: secondary sat at
      // 7.1t from a r5 flank for 3000t). Vs 2+ armour at the flank with a hurt
      // hull, edge-hug instead of closing point-blank.
      const holderMem = ctx.memList.find(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 240 && dist(m.x, m.y, homeOb.x, homeOb.y) <= homeOb.radius + FP * 4);
      if (bal.eN >= 2 && hpFrac < 0.5 && dHome <= homeOb.radius) {
        // v12: edge-hug orbit only once INSIDE the radius — from outside, chasing
        // the sweeping 0.92r goal point lags permanently at 5-7t vs r5 and the
        // contest never registers (m_b966 g2, 2846t); drive at a static 0.92r
        // edge point instead (centre-point drive closes point-blank vs 2+ armour)
        goal = occupierGoal(u, homeOb, true, 0.55, 0.92); arriveR = FP * 0.4;
      } else if (bal.eN >= 2 && hpFrac < 0.5) {
        // v21: centre drive (contest registers at the radius crossing; the static
        // 0.92r edge point wedges in tight flank pockets — mochi/waypoint family)
        goal = [homeOb.x, homeOb.y]; arriveR = FP * 1.2;
      } else if (pair31Sync && dHome > homeOb.radius) {
        // v31: pair-contest MBT drives at the flank centre, but forces the
        // midClear escalated search once A* returns partial paths: ringed
        // flanks (9adc F2 rock ring, 2-wide north gap) fail minClear
        // (hull+0.55) and partial paths cycled at the east wall for 900t
        // (partialN 2->10, contest never registered). midClear threads
        // 2-wide gaps (mochi F2 southern corridor precedent).
        if ((s.partialN || 0) >= 1) { s.navEscalate = 1; s.escMinNext = 0; }
        goal = [homeOb.x, homeOb.y]; arriveR = FP * 0.5;
      } else if (dHome <= homeOb.radius * 0.7 && holderMem) {
        goal = occupierGoal(u, homeOb, true, 0.55); arriveR = FP * 0.4;
      } else if (myTarget && laneBlockedNow && dTgt <= 30 && dist(myTarget.x, myTarget.y, homeOb.x, homeOb.y) <= homeOb.radius + FP * (myFlankTask.arm34 ? 12 : 8)) {
        // advance on the holder until the lane clears — orbiting behind forest
        // contests but never kills, and a live holder re-leaks the tick we leave.
        // v10: only when the target is actually at this flank — a lane-blocked
        // centre-area target parked the tasked MBT at the centre edge (dC7,
        // outside the radius) contesting neither objective (3cc injection).
        goal = [myTarget.x, myTarget.y]; arriveR = FP * 3.5;
      } else {
        // drive at the objective CENTRE with a tight arrive radius: an orbit goal
        // tile next to the holder's hull reads as reached from just outside the
        // radius (3cc g2: MBT parked at 5.1t vs r5.0 for 700t, contest never
        // registered). Centre-aimed paths end on the nearest reachable tile
        // inside the radius; the orbit branch above takes over once well inside.
        goal = [homeOb.x, homeOb.y]; arriveR = FP * 0.5;
      }
    } else if (ctx.lastStand && ctx.centreLeak && homeOb === centre && !ctx.otherMbtAlive && (ctx.emptyFlanks || []).length && ((ctx.centreHolderN >= 2 && ctx.centreHolderHp >= 0.55 && hpFrac < 0.35) || (o.score[SIDE] - o.score[1 - SIDE] > 2 * Math.max(0, R.maxTicks - tickNow) + 200 && ctx.centreHolderN >= 1))) {
      // v11 last-stand MBT: contesting 2+ healthy holders at <35% hp donates the
      // elimination in ~200t; scoring an empty flank preserves the last armour
      // and forces the enemy to split (centre bleed stops or the flank trades
      // 1v1). Ahead-protect: a lead flank scoring can defend also flank-scores.
      // Otherwise the drive-in/contest branches below still own the centre.
      const ef = ctx.emptyFlanks.map(i => objectives[i]).sort((a, b) => distT(u.x, u.y, a.x, a.y) - distT(u.x, u.y, b.x, b.y))[0];
      goal = occupierGoal(u, ef, true, primary ? 0 : 0.55, 0.85); arriveR = FP * 0.4;
    } else if (homeOb === centre && centre && ctx.centreState && ctx.centreState.owner !== SIDE && (ctx.centreState.state === "held" || ctx.centreState.state === "contested") && dHome <= centre.radius + FP * 3.5 && tickNow - lastCentreContact > 240 && (hpFrac >= 0.35 || myLead < 0)) {
      // v12 blind contest: at/inside the radius of a contested/enemy centre but no
      // contact near centre for 240t+ — a sight blocker (building height on the
      // point tiles) hides the holder, so the orbit contests blind while flanks
      // bleed (m_b966 g1: hp49 holder 3t away unseen for 2800t, turret frozen,
      // zero shells; owner reads null while contested, and the point itself sits
      // inside the building block, unreachable). Cross to the far-side edge of the
      // radius: A* routes around the blocker and LOS to the holder clears.
      if (dHome > FP * 0.5) {
        const rr = centre.radius * 0.85;
        goal = [centre.x + (centre.x - u.x) / dHome * rr, centre.y + (centre.y - u.y) / dHome * rr]; arriveR = FP * 0.8;
      } else { goal = ptAt(1, centre.radius * 0.85); arriveR = FP * 0.8; }
    } else if (staging44) {
      // v44 primary staging: vs a held 2MBT+missile centre, the primary
      // stages at the rally ring (22t from the holders — outside their
      // 20t sensor, so the missile cannot lock) while the secondary
      // searches and the scouts sweep; centre-edge trading feeds the
      // missile volleys (omega seed3: primary died static at dC6).
      // But a rally-parked primary cannot support the searcher
      // (hunter 2323661502: searcher died solo in the crossfire) —
      // when the band point (r+8) has a clear firing lane to a centre
      // holder, stage there and trade as the pair's gun.
      goal = rallyPt; arriveR = FP * 2;
    } else if (screenedSearch44) {
      goal = searchGoalNow44; arriveR = FP * 4; speedCap = 0.5;
      // egress: queued nose-to-tail with the primary at centre, forward
      // throttle wedges into the friendly hull (unit-blocked) forever;
      // reverse out until the heading aligns with the search goal
      const nearU44 = Math.min(...friends.filter(f => f.id !== u.id).map(f => distT(u.x, u.y, f.x, f.y)), ...o.contacts.map(c => distT(u.x, u.y, c.x, c.y)), 99);
      if (nearU44 < 2.5 && Math.abs(angDiff(u.heading, angleTo(u.x, u.y, goal[0], goal[1]))) > 700) reverse = true;
    } else if (false && !ctx.otherMbtAlive && centre && homeOb === centre && (o.score[SIDE] - o.score[1 - SIDE]) > -300 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && u.hp < (myTarget.hpFrac / FP) * (R.units[myTarget.kind].hp || 100) * 0.75 && dist(myTarget.x, myTarget.y, centre.x, centre.y) <= centre.radius + FP * 4) {
      // v44 shadow-contest: sole hull ahead on score but losing the
      // hp race vs the centre holder — contest from a ridge-shadow
      // tile inside the radius (no LOS either way: score stays
      // frozen, the holder's shells are refused, lead holds to the
      // clock) instead of trading to death (starter 3428989595)
      let sh44 = null, shBd44 = 1e9;
      // robust shadow: blocked from the holder's memory position
      // and its 4t neighbourhood (the holder repositions)
      const robustShadow44 = (cx44, cy44) => !losClear44(myTarget.x, myTarget.y, cx44, cy44, 20) && !losClear44(myTarget.x + FP * 4, myTarget.y, cx44, cy44, 20) && !losClear44(myTarget.x - FP * 4, myTarget.y, cx44, cy44, 20) && !losClear44(myTarget.x, myTarget.y + FP * 4, cx44, cy44, 20) && !losClear44(myTarget.x, myTarget.y - FP * 4, cx44, cy44, 20);
      // holding the current tile counts when it is already shadowed
      if (robustShadow44(u.x, u.y)) { sh44 = [u.x, u.y]; shBd44 = 0; }
      for (let k44 = 0; k44 < 16; k44++) {
        const a44 = (k44 / 16) * 2 * Math.PI;
        for (const r44 of [0.45, 0.75]) {
          const cx44 = centre.x + Math.cos(a44) * centre.radius * r44, cy44 = centre.y + Math.sin(a44) * centre.radius * r44;
          const [ctx44, cty44] = tileOf(cx44, cy44);
          if (!passAt(ctx44, cty44)) continue;
          if (!robustShadow44(cx44, cy44)) continue;
          const dd44 = dist(u.x, u.y, cx44, cy44);
          if (dd44 < shBd44) { shBd44 = dd44; sh44 = [cx44, cy44]; }
        }
      }
      if (sh44) { goal = sh44; arriveR = FP * 1.5; }
      else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 3.5; }
    } else if (hopGoal48) {
      goal = hopGoal48; arriveR = hopArrive48;
    } else if (myTarget && dTgt <= 14 && ((s.pbStall44 || 0) >= 80 || ((s.pbStallNoLive44 || 0) >= (armourMem40 >= 2 ? 60 : 90) && !shellLaneClear45(u.x, u.y, myTarget.x, myTarget.y) && (myTarget.kind === "mbt" || myTarget.kind === "apc")) || ((s.blindStall46 || 0) >= 200 && o.smokes && o.smokes.length > 0 && (myTarget.kind === "mbt" || myTarget.kind === "apc")))) {
      // v44: point-blank cluster deadlock (holder 1161830751: 7 hulls
      // in a 6t cluster, every lane friendly-blocked, 0-0 for 1100t) —
      // hop to a verified LOS-clear tile first (low-ridge LOS blocks
      // survive blind perpendicular hops), else perpendicular
      let pbGoal44 = null, pbBd44 = 1e9;
      // LOS-clear search only when the stall accumulated without
      // contact (height-ridge LOS block); contact stalls keep the
      // perpendicular settle hop
      // height-ridge block test: ground above the sight line between
      // hull and target (forest range-cut stalls keep the settle hop)
      let heightBlocked44 = false;
      {
        const [hstx44, hsty44] = tileOf(u.x, u.y), [httx44, htty44] = tileOf(myTarget.x, myTarget.y);
        const hh044 = heightAt(hstx44, hsty44) + 6, hh144 = heightAt(httx44, htty44) + 3;
        const hsteps44 = Math.max(2, Math.ceil(dist(u.x, u.y, myTarget.x, myTarget.y) / (FP / 2)));
        for (let hi44 = 1; hi44 < hsteps44; hi44++) {
          const ht44 = hi44 / hsteps44;
          const htx44 = Math.floor((u.x + (myTarget.x - u.x) * ht44) / FP), hty44 = Math.floor((u.y + (myTarget.y - u.y) * ht44) / FP);
          if (inMap(htx44, hty44) && heightAt(htx44, hty44) > hh044 + (hh144 - hh044) * ht44) { heightBlocked44 = true; break; }
        }
      }
      // v45: sole hull included (3257 g2: otherMbtAlive gate skipped the
      // clear-lane search entirely; the sole MBT thrash-hopped 240t behind a
      // lip and never fired). Shell-clear candidates outrank LOS-only ones;
      // wider radii reach around real lips.
      // v46: crest/LOS-seeking widening — the search also arms when the
      // shell lane (not just the sight line) is blocked, and on a sustained
      // blind stall (armour memory point-blank but unseen 120t+: smoke/lip
      // blindness, 7d85 g1 t1040-1240). Blind candidates must regain real
      // LOS (sight line clear AND no smoke segment), and higher ground is
      // scored in so the hull climbs onto the crest instead of hovering
      // blind below it. Trigger thresholds unchanged (8c62 guard: the v45
      // regression came from widening the standoff trigger, not the search).
      const blind46 = (s.blindStall46 || 0) >= 200 && o.smokes && o.smokes.length > 0;
      const smokeBlocks46 = (x1, y1, x2, y2) => {
        if (!o.smokes || !o.smokes.length) return false;
        const dx46 = x2 - x1, dy46 = y2 - y1, len246 = dx46 * dx46 + dy46 * dy46;
        for (const sm46 of o.smokes) {
          let t46 = len246 > 0 ? ((sm46.x - x1) * dx46 + (sm46.y - y1) * dy46) / len246 : 0;
          t46 = Math.max(0, Math.min(1, t46));
          const px46 = x1 + dx46 * t46, py46 = y1 + dy46 * t46;
          if (Math.hypot(sm46.x - px46, sm46.y - py46) < sm46.radius) return true;
        }
        return false;
      };
      const [utx46, uty46] = tileOf(u.x, u.y);
      const uH46 = heightAt(utx46, uty46);
      const laneVeto46 = false;
      for (let k44 = 0; k44 < ((((s.pbStallNoLive44 || 0) >= 40 && (heightBlocked44 || !shellLaneClear45(u.x, u.y, myTarget.x, myTarget.y))) || blind46) ? 16 : 0); k44++) {
        const a44 = (k44 / 16) * 2 * Math.PI;
        for (const r44 of [4, 6, 9, 12]) {
          const cx44 = u.x + Math.cos(a44) * FP * r44, cy44 = u.y + Math.sin(a44) * FP * r44;
          const [ctx44, cty44] = tileOf(cx44, cy44);
          if (!passAt(ctx44, cty44)) continue;
          if (homeOb === centre && dHome <= centre.radius + FP * 2 && dist(cx44, cy44, centre.x, centre.y) > centre.radius + FP * 4) continue;
          const sh45 = shellLaneClear45(cx44, cy44, myTarget.x, myTarget.y);
          if (blind46) { if (!losClear44(cx44, cy44, myTarget.x, myTarget.y, 20) || smokeBlocks46(cx44, cy44, myTarget.x, myTarget.y)) continue; }
          else if (!sh45 && !losClear44(cx44, cy44, myTarget.x, myTarget.y, 20)) continue;
          if (friendlyInLane({ id: u.id, x: cx44, y: cy44 }, myTarget.x, myTarget.y, friends)) continue;
          const dd44 = dist(u.x, u.y, cx44, cy44) - (sh45 ? FP * 3 : 0);
          if (dd44 < pbBd44) { pbBd44 = dd44; pbGoal44 = [cx44, cy44]; }
        }
      }
      // cluster wedge: hop goal unreachable behind friendly hulls —
      // drive directly away from the nearest friendly hull to open
      // the lane (starter 2027808452: 4 hulls static 800t)
      const wedgeFriend44 = (s.pbStall44 || 0) >= 80 ? friends.filter(f => f.id !== u.id && f.alive && !(R.units[f.kind] && R.units[f.kind].air)).sort((x, y) => distT(u.x, u.y, x.x, x.y) - distT(u.x, u.y, y.x, y.y))[0] : null;
      if (pbGoal44 && laneVeto46) { goal = pbGoal44; arriveR = FP * 1; }
      else if (wedgeFriend44 && distT(u.x, u.y, wedgeFriend44.x, wedgeFriend44.y) < 4) {
        const wa44 = Math.atan2(u.y - wedgeFriend44.y, u.x - wedgeFriend44.x);
        goal = [u.x + Math.cos(wa44) * FP * 6, u.y + Math.sin(wa44) * FP * 6]; arriveR = FP * 1.5;
      }
      else if (pbGoal44) { goal = pbGoal44; arriveR = FP * 1; }
      else {
        // perpendicular hop, candidate-scored: lane-open first, then
        // shell-lane clear, LOS regain, centre containment, partner
        // separation — blind hops crossed partner lanes (house bisect)
        const pbAng44 = angleTo(u.x, u.y, myTarget.x, myTarget.y);
        let pbBest44 = null, pbBestScore44 = -1e9;
        for (const side44 of [1, -1]) for (const fwd44 of [0, 2, -2]) {
          const rad44 = ((pbAng44 + side44 * (FULL / 4)) / FULL) * 2 * Math.PI;
          const fRad44 = (pbAng44 / FULL) * 2 * Math.PI;
          const cx44 = u.x + Math.cos(rad44) * FP * 4.5 + Math.cos(fRad44) * FP * fwd44;
          const cy44 = u.y + Math.sin(rad44) * FP * 4.5 + Math.sin(fRad44) * FP * fwd44;
          const [ctx44, cty44] = tileOf(cx44, cy44);
          if (!passAt(ctx44, cty44)) continue;
          let sc44 = 0;
          if (!friendlyInLane({ id: u.id, x: cx44, y: cy44 }, myTarget.x, myTarget.y, friends)) sc44 += 4;
          if (!lineBlocked(cx44, cy44, myTarget.x, myTarget.y)) sc44 += 2;
          if (!o.contacts.some(c => c.id === myTarget.id) && losClear44(cx44, cy44, myTarget.x, myTarget.y, 20)) sc44 += 3;
          if (homeOb === centre && dHome <= centre.radius + FP * 2 && dist(cx44, cy44, centre.x, centre.y) <= centre.radius) sc44 += 2;
          if (partner41 && dist(cx44, cy44, partner41.x, partner41.y) < FP * 3) sc44 -= 3;
          if (sc44 > pbBestScore44) { pbBestScore44 = sc44; pbBest44 = [cx44, cy44]; }
        }
        if (pbBest44) { goal = pbBest44; arriveR = FP * 1; }
      }
      // alignment stalls: no goal override — occupier orbit resumes
      if ((s.pbStall44 || 0) >= 110) s.pbStall44 = 0;
    } else if (weakHolder && hpFrac > 0.45 && homeOb === centre && !join40) {
      goal = [weakHolder.x, weakHolder.y]; arriveR = FP * 3;
    } else if (crippledContest) {
      // edge-hug contest at 0.92r: inside the radius (stops scoring), maximally far
      // from the holder; clear the firing lane first so the trade actually happens
      if (myTarget && laneBlockedNow && dTgt <= 30) {
        const ct = (((myTarget.kind === "mbt" || myTarget.kind === "apc") && bal.eN <= 1 && !ctx.missileMem && !ctx.missileThreat && hpFrac < 0.35 && myLead < 0) ? clearLaneRing35(myTarget.x, myTarget.y) : null) || clearLaneTile(myTarget.x, myTarget.y);
        goal = ct || [myTarget.x, myTarget.y]; arriveR = ct ? FP * 1.2 : FP * 3.5;
      } else {
        goal = occupierGoal(u, centre, true, primary ? 0 : 0.55, 0.92); arriveR = FP * 0.4;
      }
    } else if (ctx.search48 && ctx.search48.unitId === u.id && !huntTgt41) {
      goal = ctx.search48.goal; arriveR = FP * 3;
    } else if (partnerHold48) {
      const paH48 = Math.atan2(u.y - partner41.y, u.x - partner41.x);
      goal = [partner41.x + Math.cos(paH48) * FP * 8, partner41.y + Math.sin(paH48) * FP * 8];
      arriveR = FP * 2; speedCap = 0.5;
    } else if (retreat48) {
      const ra48 = Math.atan2(u.y - partner41.y, u.x - partner41.x);
      goal = [partner41.x + Math.cos(ra48) * FP * 6, partner41.y + Math.sin(ra48) * FP * 6];
      arriveR = FP * 1.5; reverse = true;
    } else if (edgeEnter) {
      goal = [centre.x, centre.y]; arriveR = FP * 2.0;
    } else if (false && huntMissile27 && missileTgt && missileTgt.hpFrac <= FP * 0.5 && distT(u.x, u.y, missileTgt.x, missileTgt.y) <= 34 && laneScreened44(u.x, u.y, missileTgt.x, missileTgt.y)) {
      // v44: finishable missile behind its MBT screen — standoff point
      // 20t from the missile rotated away from the screening hull
      // (hunter 3724842645: missile hp8 screened 300t, sole hunter
      // lost the MBT trade by one volley; huntTgt41 captured first)
      const scrMem44 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < (m.speed < 2500 ? 1200 : 300)).sort((x, y) => distT(u.x, u.y, x.x, x.y) - distT(u.x, u.y, y.x, y.y))[0];
      const baseA44 = Math.atan2(u.y - missileTgt.y, u.x - missileTgt.x);
      const scrA44 = scrMem44 ? Math.atan2(scrMem44.y - missileTgt.y, scrMem44.x - missileTgt.x) : baseA44;
      let dA44 = baseA44 - scrA44; while (dA44 > Math.PI) dA44 -= 2 * Math.PI; while (dA44 < -Math.PI) dA44 += 2 * Math.PI;
      const finA44 = baseA44 + (dA44 >= 0 ? 0.7 : -0.7);
      goal = [missileTgt.x + Math.cos(finA44) * FP * 20, missileTgt.y + Math.sin(finA44) * FP * 20]; arriveR = FP * 2;
    } else if (missileKite48) {
      s.flankNav = 1;
      const mm48 = kiteMissile48;
      const flanks48 = objectives.map((ob, i) => i).filter(i => i !== centreIdx).map(i => objectives[i]).sort((a, b) => dist(b.x, b.y, mm48.x, mm48.y) - dist(a.x, a.y, mm48.x, mm48.y));
      let myOb48 = flanks48.length ? (!partner41 ? flanks48[0] : (primary ? flanks48[0] : (flanks48[1] || flanks48[0]))) : centre;
      const dM48 = distT(u.x, u.y, mm48.x, mm48.y);
      if (dM48 < 44) {
        const away48 = angleTo(mm48.x, mm48.y, myOb48.x, myOb48.y);
        const rad48 = (away48 / FULL) * 2 * Math.PI;
        goal = [myOb48.x + Math.cos(rad48) * (myOb48.radius + FP * 6), myOb48.y + Math.sin(rad48) * (myOb48.radius + FP * 6)]; arriveR = FP * 1.2;
        // sole hull: equal-speed chaser keeps shell range forever —
        // only a LOS break stops the next shell (hp35 dies to one rear
        // hit). Prefer a flank-ring tile the nearest armour memory
        // cannot see.
        if (!partner41) {
          const chaser48 = aliveArm41.filter(m => tickNow - m.last < 300).sort((a, b) => distT(u.x, u.y, a.x, a.y) - distT(u.x, u.y, b.x, b.y))[0];
          if (chaser48 && distT(u.x, u.y, chaser48.x, chaser48.y) <= 26) {
            let bestK48 = null, bsK48 = -1;
            for (let k48 = 0; k48 < 16; k48++) {
              const a48 = (k48 / 16) * 2 * Math.PI;
              for (const r48 of [myOb48.radius / FP + 2, myOb48.radius / FP + 6, myOb48.radius / FP + 11]) {
                const cx48 = myOb48.x + Math.cos(a48) * FP * r48, cy48 = myOb48.y + Math.sin(a48) * FP * r48;
                const [tx48, ty48] = tileOf(cx48, cy48);
                if (!passAt(tx48, ty48)) continue;
                if (distT(cx48, cy48, mm48.x, mm48.y) < 42) continue;
                const blocked48 = !losClear44(chaser48.x, chaser48.y, cx48, cy48, 30);
                const sc48 = (blocked48 ? 1000 : 0) + distT(cx48, cy48, chaser48.x, chaser48.y);
                if (sc48 > bsK48) { bsK48 = sc48; bestK48 = [cx48, cy48]; }
              }
            }
            if (bestK48) { goal = bestK48; arriveR = FP * 1.2; }
          }
        }
      } else {
        goal = occupierGoal(u, myOb48, true, 0, 0.85); arriveR = FP * 0.4;
        speedCap = 0.3;
      }
    } else if (lockBreakGoal44) {
      // after the screened-finish branch: a finishable screened
      // missile is killed from the standoff, not ducked from
      // (hunter 3724842645 regressed when lock-break captured first)
      goal = lockBreakGoal44; arriveR = FP * 1.5;
    } else if (huntTgt41) {
      // v41: band-trade the parked/lone armour from ~16t on the centre
      // side and settle to fire; close point-blank only to finish a
      // weakened target. Closing solo at full speed into an actively
      // trading band MBT fed the hunter (starter 2563011894: hunter
      // ate shells through the speed gate and died 1v1 while the
      // partner sat out of range). The partner's turret joins via the
      // squad focus override below.
      s.flankNav = 1;
      const dH41 = distT(u.x, u.y, huntTgt41.x, huntTgt41.y);
      if (converge41 || huntTgt41.hpFrac < FP * 0.55) {
        // converge is a won endgame trade: close and finish (band-trading
        // a lone APC from 16t through a blocked lane scored 0 for 3300t
        // in dec876 g2 while the APC bled the flank). A blocked lane at
        // point blank must sidestep to a clear-lane tile, not sit: both
        // hulls froze 5t from a 28hp MBT for 2800t (d46d g2).
        if (!tgtLive && ncBlindFire43) {
          // v43: memory-only converge under blind fire — the capped
          // creep (speedCap 0.3, arriveR 4) threaded the centre
          // pocket at ~1t/50t and ate two shells unseen (starter
          // 3041712678). Charge the memory point at full speed to
          // force point-blank contact; front-steer keeps the front
          // armour on the threat.
          goal = [huntTgt41.x, huntTgt41.y]; arriveR = FP * 1.5;
        } else if (dH41 <= 16 && (lineBlocked(u.x, u.y, huntTgt41.x, huntTgt41.y) || friendlyInLane(u, huntTgt41.x, huntTgt41.y, friends))) {
          goal = clearLaneTile(huntTgt41.x, huntTgt41.y, true) || [huntTgt41.x, huntTgt41.y]; arriveR = FP * 1.2;
        } else {
          goal = [huntTgt41.x, huntTgt41.y]; arriveR = FP * 4;
          if (dH41 <= 14) speedCap = 0.3;
        }
      } else if (laneBlockedNow && dH41 <= 24) {
        if (dH41 <= 12) { goal = clearLaneTile(huntTgt41.x, huntTgt41.y, true) || [huntTgt41.x, huntTgt41.y]; arriveR = FP * 1.2; }
        else { goal = [huntTgt41.x, huntTgt41.y]; arriveR = FP * 9; }
      } else if (dH41 <= 24 && (lineBlocked(u.x, u.y, huntTgt41.x, huntTgt41.y) || friendlyInLane(u, huntTgt41.x, huntTgt41.y, friends) || !shellLaneClear45(u.x, u.y, huntTgt41.x, huntTgt41.y))) {
        // v49: standoff band-trade with a dead lane just burns ammo/time —
        // take the verified firing tile instead.
        goal = [huntTgt41.x, huntTgt41.y]; arriveR = FP * 1.2;
      } else {
        const towardC41 = angleTo(huntTgt41.x, huntTgt41.y, centre.x, centre.y);
        const radH41 = (towardC41 / FULL) * 2 * Math.PI;
        goal = [huntTgt41.x + Math.cos(radH41) * FP * 16, huntTgt41.y + Math.sin(radH41) * FP * 16]; arriveR = FP * 2;
        if (dH41 <= 20 && !lineBlocked(u.x, u.y, huntTgt41.x, huntTgt41.y)) speedCap = 0.3;
      }
      // stuck escalation (join40 family): the hunt path threads the
      // centre hull pocket and waypoint-captures (e806 g2: pi 2->6 in
      // 150t, hull never left the centre). Skip + escalate + repath.
      if (distT(u.x, u.y, huntTgt41.x, huntTgt41.y) > 6) {
        if (!s.hunt41Pos || dist(u.x, u.y, s.hunt41Pos[0], s.hunt41Pos[1]) > FP * 2) { s.hunt41Pos = [u.x, u.y]; s.hunt41Since = tickNow; }
        else if (tickNow - (s.hunt41Since || 0) > 60) { s.navEscalate = 1; s.escMinNext = 0; if (s.path && s.pi < s.path.length - 1) s.pi++; s.path = null; s.lastRepath = -999; s.hunt41Pos = [u.x, u.y]; s.hunt41Since = tickNow; }
      }
    } else if (survive41) {
      // v41: lone fresh armour + big lead + losing hp trade: split to
      // the flanks and kite. The enemy MBT can chase only one scorer;
      // holding centre instead donates the elimination (aadbf g1/g2).
      s.flankNav = 1;
      const e41 = loneArm41;
      const flanks41 = objectives.map((ob, i) => i).filter(i => i !== centreIdx).map(i => objectives[i]).sort((a, b) => dist(b.x, b.y, e41.x, e41.y) - dist(a.x, a.y, e41.x, e41.y));
      let myOb41 = centre;
      if (flanks41.length) myOb41 = !partner41 ? flanks41[0] : (primary ? flanks41[0] : (flanks41[1] || flanks41[0]));
      const dE41 = distT(u.x, u.y, e41.x, e41.y);
      // sole MBT: run the lead math. Flank scoring (2/tick) vs centre
      // (4/tick) shrinks the lead 2/tick; while the projected lead at
      // maxTicks stays positive, stay on the far flank and never
      // re-enter the enemy gun range (re-contest approaches ate two
      // shells per entry, starter 2084311110). Only when the math
      // fails, contest the centre from the far edge to stop the bleed.
      if (!partner41 && flanks41.length) {
        // v42: shrink from real objective weights (w1 flanks shrink
        // 3/tick vs w4 centre, not the hardcoded 2 — b67d map).
        const shrink42 = (centre ? centre.weight : 4) - (flanks41[0] ? flanks41[0].weight : 2);
        const flankMath41 = lead41 - shrink42 * (4800 - tickNow) > 0;
        if (flankMath41) {
          let myFlank41 = flanks41[0];
          if (flanks41[1] && distT(e41.x, e41.y, myFlank41.x, myFlank41.y) < 16) myFlank41 = flanks41[1];
          if (dE41 <= 20) {
            const awayS41 = angleTo(e41.x, e41.y, myFlank41.x, myFlank41.y);
            const radS41 = (awayS41 / FULL) * 2 * Math.PI;
            goal = [myFlank41.x + Math.cos(radS41) * (myFlank41.radius + FP * 8), myFlank41.y + Math.sin(radS41) * (myFlank41.radius + FP * 8)]; arriveR = FP * 1.2;
          } else {
            goal = occupierGoal(u, myFlank41, true, 0, 0.85); arriveR = FP * 0.4;
            speedCap = 0.3;
          }
        } else if (dE41 <= 14) {
          const awayS41 = angleTo(e41.x, e41.y, flanks41[0].x, flanks41[0].y);
          const radS41 = (awayS41 / FULL) * 2 * Math.PI;
          goal = [flanks41[0].x + Math.cos(radS41) * (flanks41[0].radius + FP * 8), flanks41[0].y + Math.sin(radS41) * (flanks41[0].radius + FP * 8)]; arriveR = FP * 1.2;
        } else {
          // v42: perimeter orbit, not a settled far-edge contest — a
          // settled crippled hull ate 3 front hits in 145t and died
          // with a 2567 lead (b67d g1). Orbiting inside the radius
          // keeps the centre contested (lead frozen) while the lone
          // MBT burns its 18 shells at a moving target; the goal
          // angle tracks the enemy bearing so the hull keeps moving.
          const eAng42 = Math.atan2(e41.y - centre.y, e41.x - centre.x);
          const gAng42 = eAng42 + (dE41 < 16 ? Math.PI : 2.2);
          goal = [centre.x + Math.cos(gAng42) * centre.radius * 0.85, centre.y + Math.sin(gAng42) * centre.radius * 0.85]; arriveR = FP * 1.2;
          // v43: reverse to the far edge so the front armour stays
          // on the threat during the transit (starter 295853050:
          // forward orbit-creep presented the rear for a 41 hit).
          if (dE41 < 20) reverse = true;
        }
      } else
      if (dE41 <= 20) {
        const away41 = angleTo(e41.x, e41.y, myOb41.x, myOb41.y);
        const rad41 = (away41 / FULL) * 2 * Math.PI;
        const rr41 = dE41 <= 13 ? myOb41.radius + FP * 10 : myOb41.radius * 0.9;
        goal = [myOb41.x + Math.cos(rad41) * rr41, myOb41.y + Math.sin(rad41) * rr41]; arriveR = FP * 1.2;
      } else {
        goal = occupierGoal(u, myOb41, true, primary ? 0 : 0.55, 0.85); arriveR = FP * 0.4;
      }
    } else if (soleOrbit42) {
      // v42: continuous perimeter orbit, bearing unknown (see
      // soleOrbit42 scope note). Rotation ~2π/185t matches MBT
      // orbit speed at r*0.85.
      const orbRef43 = droneMem42 || (threatPt42 ? { x: threatPt42[0], y: threatPt42[1] } : null);
      const oAng42 = (orbRef43 ? Math.atan2(orbRef43.y - centre.y, orbRef43.x - centre.x) : 0) + Math.PI + tickNow * 0.034;
      goal = [centre.x + Math.cos(oAng42) * centre.radius * 0.85, centre.y + Math.sin(oAng42) * centre.radius * 0.85]; arriveR = FP * 1.2;
    } else if (blindFar42) {
      // v42: hold centre from the edge point maximizing the minimum
      // range to every missile threat (lock range-break, see
      // blindFar42 scope note). The secondary offsets its edge
      // bearing so the pair does not stack on one tile and wedge.
      let bestAng42 = 0, bestMin42 = -1;
      for (let k = 0; k < 16; k++) {
        const a = k * Math.PI / 8;
        const px = centre.x + Math.cos(a) * centre.radius * 0.8, py = centre.y + Math.sin(a) * centre.radius * 0.8;
        let mn = 1e9;
        for (const tp of threatPts42) mn = Math.min(mn, Math.hypot(px - tp[0], py - tp[1]) / FP);
        if (mn > bestMin42) { bestMin42 = mn; bestAng42 = a; }
      }
      const bAng42 = bestAng42 + (primary ? 0 : 0.55);
      goal = [centre.x + Math.cos(bAng42) * centre.radius * 0.8, centre.y + Math.sin(bAng42) * centre.radius * 0.8]; arriveR = FP * 1.2;
    } else if (pairPreserve43) {
      // v43 pair preservation (see pairPreserve43 scope note).
      if (myTarget && laneBlockedNow && dTgt <= 30) {
        const ct43 = clearLaneTile(myTarget.x, myTarget.y, true);
        goal = ct43 || ptAt(1, FP * 10); arriveR = FP * 1.2;
      } else { goal = ptAt(1, FP * 10); arriveR = FP * 1.5; }
      if (myTarget && dTgt <= 30) speedCap = 0.25;
      // v43b: retreat fast while inside 24t — creeping at settle
      // speed toward the band point drifted the preserved hull
      // (and its scout escort) into the partner's reverse path
      // (starter 56502658: partner wedged point-blank, died).
      // Scoped to no-missile pictures: vs a missile the fast
      // reverse broke the pair trade timing (4732 g1/g2 both
      // flipped to losses); the settle creep keeps volleys.
      // Only when the partner is worn and needs the lane clear
      // to retreat: with a fresh partner the fast reverse stops
      // the preserved hull's volleys and breaks the pair trade
      // timing (4732 g1/g2 flipped to losses; partner hp160).
      if (myTarget && dTgt < 24 && partner41 && partner41.hp / partner41.maxHp < 0.75) reverse = true;
    } else if (crippledBand) {
      // preserve the last armour at the edge band with a clear lane: shells trade,
      // the hull survives, and a scout (or the score lead) carries the contest math
      if (myTarget && laneBlockedNow && dTgt <= 30) {
        const ct = (((myTarget.kind === "mbt" || myTarget.kind === "apc") && bal.eN <= 1 && !ctx.missileMem && !ctx.missileThreat && hpFrac < 0.35 && myLead < 0) ? clearLaneRing35(myTarget.x, myTarget.y) : null) || clearLaneTile(myTarget.x, myTarget.y, true);
        goal = ct || ptAt(1, FP * 3); arriveR = FP * 1.2;
      } else { goal = ptAt(1, FP * 3); arriveR = FP * 1.5; }
      // v39: settle to fire — reversing at dTgt<16 kept the hull at speed
      // and the speed/aim gates ate its volleys (4fac g2: 1 hit in 3000t).
      // With a live armour target in range the band trade only happens
      // from a settled hull; the reverse stays for soft/no-target cases.
      if (myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt <= 30) speedCap = 0.25;
      else if (myTarget && dTgt < 16) reverse = true;
    } else if (regroup) {
      // v43: with the partner inside the centre, rally to the
      // centre band, not the r+14 point on the hull's bearing —
      // a crippled hull north of the centre backed further
      // north into drone-spotted missile cover and died
      // (hunter 1788458060).
      const farSide43 = partnerInside41 && centre && dHome <= centre.radius + FP * 8 && ((u.x - centre.x) * (partner41.x - centre.x) + (u.y - centre.y) * (partner41.y - centre.y) < 0);
      goal = farSide43 ? ptAt(1, FP * 3) : rallyPt; arriveR = FP * 1.5;
      // v8: a rally point with a blocked lane is a parking spot, not a firing
      // position — regroup to a verified clear-lane tile when we have a target
      // v21: but not while inside enemy weapon range — the nearest clear-lane
      // tile sat 19t from two MBTs and the rallying entrant traded stationary
      // there until death (spark-1 g1 MBT#4 hp160->18 at the stage tile,
      // partner 25t out). Rally out of range first; lane second.
      if (myTarget && laneBlockedNow && dTgt <= 30 && dTgt >= 24) {
        const ct = clearLaneTile(myTarget.x, myTarget.y, true);
        if (ct) { goal = ct; arriveR = FP * 1.2; }
      }
      if (myTarget && dTgt < 24 && true) reverse = true;
    } else if (((s.ncN43 || 0) >= 120 || ncBlindFire43) && myTarget && !tgtLive && homeOb === centre && !partner41) {
      // v43 stage-2 freeze exit (see in-band hop note): leave the
      // pocket to the band instead of re-entering on the drive-in.
      // At point blank (dTgt<=8) the band exit path wedges against
      // the enemy hull/terrain and the hull sits rear-on taking
      // blind hits (starter 1549107668: 400t at 3-5t, two 41hp
      // rear hits). Hop to a verified clear-lane tile instead to
      // change the sight line, reversing if the tile is behind.
      // v43 perf: cache the clear-lane scan for 25t per target
      // tile — the pocket branches re-ran it every tick and
      // pushed tick p99/max over v42 (live timeouts 343).
      const ctKey43 = myTarget.id + ":" + (myTarget.x >> 16) + "," + (myTarget.y >> 16) + ":" + (tickNow / 25 | 0);
      if (s.ctKey43 !== ctKey43) { s.ctKey43 = ctKey43; s.ctS2c43 = dTgt <= 8 ? (clearLaneTile(myTarget.x, myTarget.y, true) || clearLaneRing35(myTarget.x, myTarget.y)) : null; }
      const ctS2 = s.ctS2c43;
      if (ctS2 && (s.ncN43 || 0) >= 160) {
        // v43: hop tile reached but still no contact — the tile
        // verified against a stale memory point (brawler
        // 3724842645: parked 100t+, enemy regained contact
        // first). Charge the memory point to force contact.
        // At the memory point itself (dTgt<2) with contact still
        // absent, sidestep 3t perpendicular instead of parking
        // on the stale point (brawler 3668339987: 200t parked
        // at dTgt0.3 in a LOS shadow, enemy fired first).
        if (dTgt < 2 && (s.ncN43 || 0) >= 200) {
          const sd43 = (angleTo(u.x, u.y, myTarget.x, myTarget.y) + (s.sidestepDir || 1) * (FULL / 4)) & (FULL - 1);
          const srd43 = (sd43 / FULL) * 2 * Math.PI;
          goal = [u.x + Math.cos(srd43) * FP * 3, u.y + Math.sin(srd43) * FP * 3]; arriveR = FP * 1.2;
        } else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 2; }
      } else if (ctS2) { goal = ctS2; arriveR = FP * 1.2; if (Math.abs(angDiff(angleTo(u.x, u.y, ctS2[0], ctS2[1]), angleTo(u.x, u.y, myTarget.x, myTarget.y))) > FULL / 4) reverse = true; }
      else { goal = ptAt(1, FP * 8); arriveR = FP * 1.5; if (dTgt < 16) reverse = true; }
    } else if ((centreLeak || ctx.scoreFrozen || ctx.centreVacant || (ctx.lastStand && ctx.centreState && ctx.centreState.owner === 1 - SIDE)) && (!ctx.usInCentre || join40 || ((pairedEntryBreak || splitEntry37) && !fMbtInside37 && partnerWait37)) && homeOb === centre && (ctx.supportETA <= syncEta || leakEmergencyCommit || !ctx.otherMbtAlive || stallBreak || pairedEntryBreak || splitEntry37 || fireBreak30 || join40)) {
      // drive INTO the radius: contesting stops the bleeding even before the trade is won.
      // v8: also when the centre is merely empty/contested (scoreFrozen, nobody
      // scoring) — band-trading at dC9-11 vs a missile draft for 900t lost the hp
      // race and the game while ahead 1921-0 (2415085369)
      // v23 F5: vs a 3+ armour mass parked in centre with <=2 friendly armour
      // near, driving to the centre point trades 2v3 at point blank and loses
      // the hp race (ec0d g1: mbt#5+scout#6 died t1171, third MBT untouched).
      // Band-trade at r+12 instead and let the scout carry the contest; the
      // mass must split or bleed hp at range. No scout alive -> drive in.
      if (ctx.enemyArmourInCentre >= 3 && ctx.fArmourNearCentre <= 2 && friends.some(f => f.kind === "scout")) {
        goal = ptAt(1, FP * 12); arriveR = FP * 1.5;
        if (myTarget && dTgt < 16) reverse = true;
      } else if (!join40 && (pairedEntryBreak || splitEntry37) && partnerWait37 && tickNow < centreOpens + 250 && dHome <= centre.radius + FP * 9 && friends.some(f => f.id !== u.id && f.kind === "mbt" && dist(f.x, f.y, centre.x, centre.y) > dHome + FP * 2)) {
        // v39 (4fac g2): paired entry still fed the lead MBT solo — it
        // crossed into the parked pair's range ~50t before its partner
        // and ate both volleys (160->20 by t672) while the partner was
        // still closing. Hold at the band (r+7, settled so band fire
        // passes the speed gate) until the partner is within r+8, then
        // both drive together. Scoped to the mutual-stall paired breaks
        // (partnerWait37, v37 lesson): a partner merely closing keeps
        // the normal sync entry.
        goal = ptAt(1, FP * 7); arriveR = FP * 1.5; speedCap = 0.3;
      } else if (join40) {
        // v40: join on the OWN bearing — the centre-point path threads
        // the partner+holder hull pocket and waypoint-captures for
        // 150t+ (c4ecc mbt#5 pi0-2 at (71,58) t500-640, never crossed).
        // An own-side inside tile (r-1) ends the path on this hull's
        // lane; stuck escalation (flk34 family) as backstop.
        goal = ptAt(1, -FP * 1); arriveR = FP * 1.2;
        if (dHome > centre.radius) {
          if (!s.join40Pos || dist(u.x, u.y, s.join40Pos[0], s.join40Pos[1]) > FP * 2) { s.join40Pos = [u.x, u.y]; s.join40Since = tickNow; }
          else if (tickNow - (s.join40Since || 0) > 60) { s.navEscalate = 1; s.escMinNext = 0; if (s.path && s.pi < s.path.length - 1) s.pi++; s.join40Pos = [u.x, u.y]; s.join40Since = tickNow; }
        }
      } else {
        goal = [centre.x, centre.y]; arriveR = FP * 2.0;
      }
    } else if (!myFlankTask && homeOb === centre && (dHome > centre.radius || (missileThreat && ctx.supportETA > 120 && hpFrac < 0.9 && dHome > centre.radius - FP * 3)) && bal.eN >= 2 && bal.eHp >= 360 && bal.eHp > Math.max(1, bal.fHpNear) * 1.15 && !soleInside) {
      // v23 open-lane retreat: an MBT caught between flank and centre vs 2+
      // armour with no friendly armour within 16t traded stationary until the
      // hp<0.8 disengage gate fired (1bad mbt#5 160->12, mbt#2 died). Fall back
      // to the rally ring at full hp and re-enter with support; inside-radius
      // centre trades are untouched (dHome > radius scope).
      goal = rallyPt; arriveR = FP * 1.5;
      // v44: vs 2+ guns, turn-and-run — reverse egress at ~0.04t/tick
      // keeps the hull in the envelope for 300t+ (omega seed0:
      // primary died reversing); facing spread is small vs the
      // exposure time saved
      if (myTarget && dTgt < 24 && true) reverse = true;
    } else if (commitBlocked) {
      // v21: the stage point (r+2.5) sits inside enemy weapon range when 2+
      // armour park on the far band — the blocked entrant traded stationary
      // there and died before its partner arrived (spark-1 m_1d3c989cc560 g1:
      // MBT#4 hp160->18 at dC8.4 t325-475 vs 2 MBT+missile, partner 25t out;
      // disengage never fired because this branch precedes it). Fall back to
      // the rally point (r+14) until support is actually close.
      if (bal.eN >= 2 && myTarget && dTgt <= 30) { goal = rallyPt; arriveR = FP * 1.5; }
      // v38 (e714): far blocked MBT closes to rally ring — sync wait at the
      // band (fA<=30t), not spawn distance (kept fA=1, breaks gated off).
      else if (dHome > homeOb.radius + FP * 20) { goal = rallyPt; arriveR = FP * 1.5; }
      else { goal = stageGoalFor(); arriveR = FP * 1.5; }
      if (myTarget && tgtIsArmour && lineBlocked(u.x, u.y, myTarget.x, myTarget.y)) {
        const ct = clearLaneTile(myTarget.x, myTarget.y);
        if (ct) { goal = ct; arriveR = FP * 1.2; }
      }
    } else if (iRelieve) {
      // v27 victim relief: reverse to the rally ring, front armour toward
      // the centre/threat, out of the unseen missile's 40t envelope
      goal = rallyPt; arriveR = FP * 1.5; reverse = true;
    } else if (iSearch) {
      // v27 blind search: drive to the inferred missile sector; gaining a
      // contact seeds missile memory and B2/emergency hunt takes over
      goal = searchPt; arriveR = FP * 6;
    } else if (!ctx.otherMbtAlive && aliveArm45.length >= 2 && hpFrac < 0.4 && myLead > 250 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && !desperate) {
      // v45 sole-hull survival kite (3257 g1: sole hp34 MBT sat static at
      // centre trading 1v2 with an 858-pt lead and died at t1187 with the
      // enemy at hp17 — elimination voids the score lead). Hold 17-20t from
      // the armour centroid, firing on reload while falling back.
      let kx45 = 0, ky45 = 0;
      for (const m45 of aliveArm45) { const d45 = Math.max(4, distT(u.x, u.y, m45.x, m45.y)); kx45 += (u.x - m45.x) / d45; ky45 += (u.y - m45.y) / d45; }
      const kd45 = Math.max(1, Math.hypot(kx45, ky45));
      goal = [u.x + kx45 / kd45 * FP * 12, u.y + ky45 / kd45 * FP * 12]; arriveR = FP * 3;
      if (dTgt < 13) reverse = true;
      speedCap = 0.35;
    } else if (disengage && !(soleInside && centreLeak) && !(armourFree && missileIsCentreHolder && huntMissile) && !emergencyHunt) {
      // v45 no-abandon: in a 2v1 pair focus, the disengaging hull holds a
      // 13t firing standoff instead of reversing away while its partner
      // duels point-blank (3257 g2 t1140-1262).
      if (pairFocus45 && partner41 && distT(partner41.x, partner41.y, aliveArm45[0].x, aliveArm45[0].y) <= 14 && hpFrac >= 0.15) {
        const sa45 = Math.atan2(u.y - aliveArm45[0].y, u.x - aliveArm45[0].x);
        goal = [aliveArm45[0].x + Math.cos(sa45) * FP * 13, aliveArm45[0].y + Math.sin(sa45) * FP * 13]; arriveR = FP * 2; reverse = false; speedCap = 0.3;
      } else {
      // lateral fallback: oscillate across the fire tile instead of parking on it
      const perp = (angleTo(homeOb.x, homeOb.y, fireTile[0], fireTile[1]) + FULL / 4) & (FULL - 1);
      const prad = (perp / FULL) * 2 * Math.PI;
      const lat = Math.sin(tickNow / 55 + u.id) * FP * 4;
      goal = [fireTile[0] + Math.cos(prad) * lat, fireTile[1] + Math.sin(prad) * lat];
      arriveR = FP * 1.5;
      if (myTarget && dTgt < 16) reverse = true;
      // v39 (4fac g2): the lateral oscillation + reverse kept the weaker
      // MBT at speed through the whole centre trade — its volleys died
      // on the speed/aim gates while the partner traded alone and died
      // (MBT#1 hp20 fired ~0 effective shells t700-980, MBT#2 died).
      // When the partner MBT is inside the centre trading and the target
      // armour is finishable (<=110hp, ~4 shells), settle on the fire
      // tile and keep firing: the pair's combined dps finishes the
      // target before the weaker hull's preservation matters.
      if (homeOb === centre && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && myTarget.hp <= 110 && dTgt <= 30 && friends.some(f => f.id !== u.id && f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 2)) {
        goal = fireTile; arriveR = FP * 1.5; reverse = false; speedCap = 0.25;
      }
      // v35: a disengaging MBT whose lane is sustained-blocked oscillates
      // without firing (4732 g2 MBT#5: 247t blocked, died hp34->0); fall
      // back to a verified clear-lane point instead so the trade continues.
      if (myTarget && laneBlockedNow && dTgt <= 30 && (s.laneBlk35 || 0) >= 25 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && bal.eN <= 1 && !ctx.missileMem && !ctx.missileThreat && hpFrac < 0.35 && myLead < 0) {
        const ct = clearLaneRing35(myTarget.x, myTarget.y);
        if (ct) { goal = ct; arriveR = FP * 1.2; }
      }
      }
    } else if (myTarget && myTarget.kind === "missile" && bal.eN <= 1 && dTgt <= 20 && enemyArmourWeak27 && !floorChaseBlocked) { // v21: 20->26 (mochi g1 missile parked dC24.4; sole MBT never closed); v42: point-blank close only vs an armour-weak picture (covered missile = MBT+missile crossfire)
      // lone missile: close inside its 6t minimum range and kill it point-blank —
      // trading shells at 10t lost a won endgame (1401181143: MBT hp15 vs missile
      // hp10 at 9.9t, missile's last rounds killed first)
      goal = [myTarget.x, myTarget.y]; arriveR = FP * 2;
    } else if (bandFocus42) {
      // v42: pair band-fire at 28t from the target missile on the
      // centre side (see bandFocus42 scope note); the secondary
      // offsets its bearing so the pair does not stack.
      const bAngF = Math.atan2(centre.y - missileTgt.y, centre.x - missileTgt.x) + (primary ? 0 : 0.35);
      goal = [missileTgt.x + Math.cos(bAngF) * FP * 19, missileTgt.y + Math.sin(bAngF) * FP * 19]; arriveR = FP * 3;
    } else if (huntMissile27 && (distT(u.x, u.y, missileTgt.x, missileTgt.y) > 22 || (enemyArmourWeak27 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26) && (!missileLive27 || lineBlocked(u.x, u.y, missileTgt.x, missileTgt.y))))) {
      // v7: secondary runs down the missile while the primary trades (cd05: missile
      // hp90 untouched in 2/2 games; its 70-dmg shells decided the solo trade)
      // v21: arriveR 20->14 (crest the hill for LOS; stopping 20t out stayed blind)
      // v27: closing continues while the lane is LOS-blocked or contact is
      // memory-only — c578 g2 sat at 20-30t with lb=1 for 300t+ and never
      // fired; closing to 8t changes the sight line and enters the
      // missile's 6t minimum-range shadow. Scoped to no healthy enemy
      // armour near: unscoped, the close drove hunters into the enemy
      // MBT's band and flipped 2802362286/3724842645 (v26 band fire won).
      const losClear27 = missileLive27 && !lineBlocked(u.x, u.y, missileTgt.x, missileTgt.y);
      const close27 = enemyArmourWeak27 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26);
      // v36: hunt the LIVE missile position when contact exists (the
      // memory point goes stale as the missile kites — b43a: MBTs
      // chased stale points at full speed, contact flickered at
      // d26-30 with speed 9500-12500, speedGate/notAligned ate every
      // firing window, 1 shell per game). With a live contact inside
      // 30t and a clear lane, settle (speedCap) so the fire gate
      // passes instead of running past the shot.
      const huntPt36 = (missileLive27 && armourFree) ? [missileLive27.x, missileLive27.y] : [missileTgt.x, missileTgt.y];
      // v44: covered hunt with no contact for 60t at <=24t (forest
      // sensor cut at the 19t point: effective range 20*0.85^n < 19)
      // — close to a 13t band point to force contact (hunter
      // 3337565728: sole hp15 hull sat contactless while the drone
      // eye rebuilt the missile lock)
      if (!missileLive27 && missileTgt && distT(u.x, u.y, missileTgt.x, missileTgt.y) <= 24) s.huntNoContact44 = (s.huntNoContact44 || 0) + 1; else s.huntNoContact44 = 0;
      if ((s.huntNoContact44 || 0) > 60 && missileTgt) {
        const hcA44 = Math.atan2(u.y - missileTgt.y, u.x - missileTgt.x);
        goal = [missileTgt.x + Math.cos(hcA44) * FP * 13, missileTgt.y + Math.sin(hcA44) * FP * 13]; arriveR = FP * 2;
      }
      if (!goal && missileCovered42 && centre) {
        // v42: band-fire a covered missile from 28t on the centre
        // side (pair trade geometry) instead of closing to the
        // hunt point inside the covering MBT's band. Lane-aware
        // (house hunter 3098215336): if the band point's lane to
        // the missile is terrain-blocked, banding wastes the trade
        // (missile hp90 untouched for 1400t while the pair died) —
        // fall back to the hunt close, which clears the lane.
        const cAng42 = Math.atan2(centre.y - missileTgt.y, centre.x - missileTgt.x);
        // v43b: covered-missile band stays at 26t — at 19t the
        // band point sits inside the covering MBT's point-blank
        // crossfire (hunter 2802362286: sole hull paid 86hp for
        // the missile kill and lost the endgame; v42's 28t band
        // won). The 19t band is for bandFocus42 pair fire only.
        // v44: 26t is beyond MBT sensor 20 — with no live contact the
        // band hull parks blind on memory (77bb: missile never even
        // contacted). Without a live contact, close to the 19t
        // centre-side point to gain sensor contact first; with a
        // live contact the 26t band + fire priority applies. A
        // terrain-blocked band lane falls back to a verified
        // clear-lane ring point instead of a blind 20t park.
        if (!missileLive27) {
          const nX44 = missileTgt.x + Math.cos(cAng42) * FP * 19, nY44 = missileTgt.y + Math.sin(cAng42) * FP * 19;
          if (!lineBlocked(nX44, nY44, missileTgt.x, missileTgt.y) && !laneScreened44(nX44, nY44, missileTgt.x, missileTgt.y)) { goal = [nX44, nY44]; arriveR = FP * 2; }
          else { const rt44 = clearLaneRing35(missileTgt.x, missileTgt.y); if (rt44) { goal = rt44; arriveR = FP * 2; } else { goal = [nX44, nY44]; arriveR = FP * 2; } }
        } else {
          const bX42 = missileTgt.x + Math.cos(cAng42) * FP * 26, bY42 = missileTgt.y + Math.sin(cAng42) * FP * 26;
          if (!lineBlocked(bX42, bY42, missileTgt.x, missileTgt.y) && !laneScreened44(bX42, bY42, missileTgt.x, missileTgt.y)) {
            goal = [bX42, bY42]; arriveR = FP * 3;
          } else {
            const rt44 = clearLaneRing35(missileTgt.x, missileTgt.y);
            if (rt44) { goal = rt44; arriveR = FP * 2; }
            else { goal = huntPt36; arriveR = missileIsCentreHolder || (close27 && !losClear27) ? FP * 8 : FP * 20; }
            if (missileLive27 && losClear27 && armourFree && distT(u.x, u.y, missileLive27.x, missileLive27.y) <= 30) { speedCap = 0.3; arriveR = FP * 14; }
          }
        }
      } else if (!goal) {
        goal = huntPt36; arriveR = missileIsCentreHolder || (close27 && !losClear27) ? FP * 8 : FP * 20;
        // v47: latched hunt closes fully (arriveR 2) on a predicted
        // intercept point vs a kiting missile (g2: missile kited
        // 71->102->71 while arriveR 8/20 parks never closed).
        if (huntLatchOn47 && !missileLive27) { goal = predictPos(missileTgt, Math.min(200, Math.round(distT(u.x, u.y, missileTgt.x, missileTgt.y) * 7))); arriveR = FP * 2; }
        if (missileLive27 && losClear27 && armourFree && distT(u.x, u.y, missileLive27.x, missileLive27.y) <= 30) { speedCap = 0.3; arriveR = FP * 14; }
      }
    } else if (myTarget && dTgt <= 10 && (s.pbStall44 || 0) >= 50 && centreOpen) {
      // v44: break the point-blank alignment/lane deadlock with a
      // short perpendicular hop away from the partner's lane
      const pbAng44 = angleTo(u.x, u.y, myTarget.x, myTarget.y);
      const pbSide44 = partner41 && Math.sin(((angleTo(u.x, u.y, partner41.x, partner41.y) - pbAng44) / FULL) * 2 * Math.PI) > 0 ? -1 : 1;
      const pbRad44 = ((pbAng44 + pbSide44 * (FULL / 4)) / FULL) * 2 * Math.PI;
      goal = [u.x + Math.cos(pbRad44) * FP * 3.5, u.y + Math.sin(pbRad44) * FP * 3.5]; arriveR = FP * 1;
      if ((s.pbStall44 || 0) >= 110) s.pbStall44 = 0;
    } else if (myTarget && laneBlockedNow && dTgt <= 16 && (s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && centreOpen && !floorChaseBlocked && hop36Pt) {
      // v36: sustained point-blank block — perpendicular verified hop
      // instead of advancing along the blocked axis (5a97: the grazing
      // sight line crossed a 4-tile forest row at every point on the
      // axis; the advance/reverse oscillation fired 2-3 shells/game).
      goal = hop36Pt; arriveR = FP * 1.2;
    } else if (myTarget && laneBlockedNow && (s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && centreOpen && !floorChaseBlocked) {
      // v43: sustained terrain block with hop36 scoped out (2+
      // armour in centre) fell into the point-blank reverse and
      // parked at the edge point firing nothing (5054 g2: target
      // at d3.6, 700t without a shot). The verified ring point
      // clears the actual lane regardless of armour count.
      // v43b: prefer the local hop (<=7t) and settle on arrival —
      // driving at ring speed through the trade ate the volleys
      // on the speed gate and presented side armour (4732 g1:
      // mbt#2 fires 3 vs v42's settled 11, died t1090).
      const ct43 = clearLaneRing35(myTarget.x, myTarget.y);
      goal = hop36Pt || ct43 || [myTarget.x, myTarget.y]; arriveR = FP * 1.2; speedCap = (hpFrac >= 0.35 && partner41) ? 0.3 : 1;
    } else if (myTarget && laneBlockedNow && dTgt >= 4 && !floorChaseBlocked) {
      // forest paralysis breaker: a blocked lane at point-blank must ADVANCE until fewer
      // than 4 forest tiles cross it (replay: both MBTs sat at dC5 for 2900 ticks, hp and
      // ammo frozen, because the point-blank branch reversed to the edge and never fired)
      // v21: vs 2+ armour the advance drives point-blank into two guns while the
      // paired MBT stays on the centre edge (starter 2563011894: secondary advanced
      // 19t into both enemy MBTs, died t2263, primary followed and died t3379,
      // eliminated while ahead 9522-248). Shift to a verified clear-lane tile instead.
      if (bal.eN >= 2 && tgtFarFromCentre && !centreLeak && ((!primary && primaryInside) || missileThreat)) { // G17: secondary-alone advance, or any advance into missile+armour
        const ct = clearLaneTile(myTarget.x, myTarget.y, true);
        goal = ct || ptAt(1, FP * 3); arriveR = FP * 1.2;
        if (dTgt < 16) reverse = true;
      } else if (hop36Pt && hopBand37) {
        // v37: band MBT sustained-blocked vs the centre holder — hop to
        // the verified clear lane instead of advancing along the axis
        goal = hop36Pt; arriveR = FP * 1.2;
      } else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 3.5; }
    } else if (myTarget && dTgt < 12 && tgtLive && !(laneBlockedNow && (s.laneBlk35 || 0) >= 50 && centreOpen && hop36Pt)) {
      // point-blank with a clear lane: reverse toward the edge point, front armour forward
      // (v36: lane-blocked point-blank vs a single armour must not
      // reverse-oscillate — it falls through to the hop branch;
      // vs 2+ armour the v35 reverse stays, 4732 g1 margin)
      goal = edgePtFor; arriveR = FP * 1.2; reverse = true;
    } else if (myTarget && dTgt <= 30 && dHome <= homeOb.radius + FP * 2) {
      // in position and in band: halt to shoot unless the lane is blocked.
      // Memory-only target: advance to regain contact — halting to "shoot" a stale
      // memory position parked an MBT for 300t taking blind fire (3041712678)
      if (!tgtLive) {
        // v43: point-blank memory freeze — hull parked at arriveR
        // of a stale memory point 2t away with zero contacts
        // (centre-pocket LOS) while the holder pair ground it
        // down (holder 2950288811: 250t parked, 3 shells/game).
        // After 40t without contact at <=8t, hop to a clear-lane
        // tile to change the sight line.
        if ((s.ncN43 || 0) >= 120 || ncBlindFire43) {
          // v43: stage-2 freeze exit — fire-tile hops inside the
          // pocket verify against a stale memory point and never
          // regain contact (brawler 3964193037: hp12 MBT sat 2t
          // away unseen for 600t). Exit to the band and re-approach.
          // Sole point-blank pockets wedge on the exit path and sit
          // rear-on (starter 1549107668): clear-lane hop instead.
          const ctKey43b = myTarget.id + ":" + (myTarget.x >> 16) + "," + (myTarget.y >> 16) + ":" + (tickNow / 25 | 0);
          if (s.ctKey43b !== ctKey43b) { s.ctKey43b = ctKey43b; s.ctS2bc43 = (!partner41 && dTgt <= 8) ? (clearLaneTile(myTarget.x, myTarget.y, true) || clearLaneRing35(myTarget.x, myTarget.y)) : null; }
          const ctS2b = s.ctS2bc43;
          if (ctS2b) { goal = ctS2b; arriveR = FP * 1.2; if (Math.abs(angDiff(angleTo(u.x, u.y, ctS2b[0], ctS2b[1]), angleTo(u.x, u.y, myTarget.x, myTarget.y))) > FULL / 4) reverse = true; }
          else { goal = ptAt(1, FP * 8); arriveR = FP * 1.5; if (dTgt < 16) reverse = true; }
        // Hop only from a damage-free standoff: if the enemy has
        // LOS and we do not, hop transit is exposure (brawler /
        // holder flips); the working oscillation handles those.
        } else if ((s.ncN43 || 0) >= 40 && partner41 && u.hp >= (s.ncHp43 || u.hp) - 10) {
          const ct43 = clearLaneTile(myTarget.x, myTarget.y) || clearLaneRing35(myTarget.x, myTarget.y);
          // v43: reverse to the hop point — driving forward to a
          // tile away from the threat presents the rear armour
          // for a 41 hit (starter 295853050 freeze-hop transit).
          if (ct43) { goal = ct43; arriveR = FP * 1.2; if (dTgt < 16 && Math.abs(angDiff(angleTo(u.x, u.y, ct43[0], ct43[1]), angleTo(u.x, u.y, myTarget.x, myTarget.y))) > FULL / 4) reverse = true; }
          else { const side43 = (angleTo(u.x, u.y, myTarget.x, myTarget.y) + FULL / 4) & (FULL - 1); const rad43 = (side43 / FULL) * 2 * Math.PI; goal = [u.x + Math.cos(rad43) * FP * 4, u.y + Math.sin(rad43) * FP * 4]; arriveR = FP * 1.2; }
        }
        // v13: sole centre occupier holds the radius instead of advancing on a
        // far memory position (turret still pre-aims the memory target)
        else if (floorChaseBlocked) { goal = occupierGoal(u, homeOb, false, primary ? 0 : 0.55); arriveR = FP * 0.4; }
        else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 3; }
      } else if (laneBlockedNow) {
        if ((s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && centreOpen && dTgt <= 16 && hop36Pt) {
          // v36: healthy-MBT sustained block — local verified hop
          // (the v35 ring below stays crippled-only for long blocks)
          goal = hop36Pt; arriveR = FP * 1.2;
        } else if (floorChaseBlocked && (s.laneBlockN || 0) < 40) {
          // hold inside; the laneBlockN>=40 clear-lane shift below still runs
          // (its candidates are in-radius edge points first)
          goal = occupierGoal(u, homeOb, false, primary ? 0 : 0.55); arriveR = FP * 0.4;
        } else if ((s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc")) {
          // v43: same sustained-block ring release in the in-band
          // halt (the v35 scope below is crippled-only).
          const ct43 = hop36Pt || clearLaneRing35(myTarget.x, myTarget.y);
          if (ct43) { goal = ct43; arriveR = FP * 1.2; speedCap = (hpFrac >= 0.35 && partner41) ? 0.3 : 1; }
          else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 3.5; }
        } else if ((s.laneBlk35 || 0) >= 25 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && bal.eN <= 1 && !ctx.missileMem && !ctx.missileThreat && hpFrac < 0.35 && myLead < 0) {
          // v35: sustained block — shift to a verified clear-lane point
          // (ring search) instead of the blind hop / close-distance drive.
          const ct = clearLaneRing35(myTarget.x, myTarget.y);
          if (ct) { goal = ct; arriveR = FP * 1.2; }
          else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 3.5; }
        } else if (dTgt > 10 && hpFrac > 0.4 && !disengage && !floorChaseBlocked) {
          // forest stalemate breaker: close the distance until fewer than 4 forest tiles
          // cross the lane (v4-vs-v3 replays showed both MBTs parked in forest, unable to
          // fire, while the game was decided on flank points)
          goal = [myTarget.x, myTarget.y]; arriveR = FP * 9;
        } else {
          const side = (angleTo(u.x, u.y, myTarget.x, myTarget.y) + FULL / 4) & (FULL - 1);
          const rad = (side / FULL) * 2 * Math.PI;
          goal = [u.x + Math.cos(rad) * FP * 5, u.y + Math.sin(rad) * FP * 5];
        }
      } else if (((missileThreat && droneThreat) || artyThreat) && tickNow < (s.sidestepUntil || 0) && u.reload > 25 && !soleInside) {
        if (!s.coverGoal || tickNow - (s.coverTick || 0) > 30) {
          let best = null, bd = FP * 11;
          for (const [tx, ty] of coverTiles) {
            const c = tileCentre(tx, ty);
            const d = dist(u.x, u.y, c[0], c[1]);
            if (d < bd) { bd = d; best = c; }
          }
          s.coverGoal = best; s.coverTick = tickNow;
        }
        if (s.coverGoal) goal = s.coverGoal;
        else {
          const side = (angleTo(u.x, u.y, myTarget.x, myTarget.y) + (s.sidestepDir || 1) * (FULL / 4)) & (FULL - 1);
          const rad = (side / FULL) * 2 * Math.PI;
          goal = [u.x + Math.cos(rad) * FP * 6, u.y + Math.sin(rad) * FP * 6];
        }
      } else if ((s.laneBlockN || 0) >= 40) {
        // v7: shift to a bearing with a VERIFIED clear lane (in-radius edge points at
        // +-0.5 rad first, then perpendicular hops); v6's blind 4-tile hop re-blocked
        const laneClearFrom = (px, py) => !lineBlocked(px, py, myTarget.x, myTarget.y) && !friendlyInLane({ id: u.id, x: px, y: py }, myTarget.x, myTarget.y, friends);
        const cands = [];
        for (const off of [0.5, -0.5, 1.0, -1.0]) {
          const a = homeOb.edgeAng + Math.round(((primary ? 0 : 0.55) + off) * FULL / (2 * Math.PI));
          const rad = (a / FULL) * 2 * Math.PI;
          cands.push([homeOb.x + Math.cos(rad) * homeOb.radius * 0.7, homeOb.y + Math.sin(rad) * homeOb.radius * 0.7]);
        }
        for (const dirn of [1, -1]) {
          const side = (angleTo(u.x, u.y, myTarget.x, myTarget.y) + dirn * (FULL / 4)) & (FULL - 1);
          const rad = (side / FULL) * 2 * Math.PI;
          cands.push([u.x + Math.cos(rad) * FP * 5, u.y + Math.sin(rad) * FP * 5]);
        }
        let picked = null, bd2 = 1e9;
        for (const c of cands) {
          if (!laneClearFrom(c[0], c[1])) continue;
          const d = distT(u.x, u.y, c[0], c[1]);
          if (d < bd2) { bd2 = d; picked = c; }
        }
        goal = picked || cands[0];
        arriveR = FP * 1.0;
        s.laneBlockN = 15; // hysteresis: don't retrigger while relocating
      } else if (armourMem40 >= 3 && bal.eN >= 2 && hpFrac < 0.6 && homeOb === centre && friends.some(f => f.kind === "scout")) {
        // v41: 3-armour picture — point-blank 2v3 grind loses both hulls
        // (e806 g2: MBTs dead t853/t1105 vs the parked third MBT's band
        // fire). Band-trade at r+10 with front to the target; the scout
        // carries the centre contest while the pair trades at range.
        goal = ptAt(1, FP * 10); arriveR = FP * 1.5;
        if (myTarget && dTgt < 16) reverse = true;
      } else if (bal.outnumbered || ctx.enemyArmourNearCentre >= 2) {
        // v5 moving trade: orbit inside the radius instead of halting stationary into a
        // 1v2 (a228) — fire-on-move covers the band inside 22 tiles
        goal = occupierGoal(u, homeOb, true, primary ? 0 : 0.55);
        arriveR = FP * 1.0; speedCap = 0.55;
      } else if (u.reload > 30) {
        // creep-orbit during the long reload: reposition + spoil enemy aim prediction;
        // settle to a halt only when the next shell is nearly ready
        goal = occupierGoal(u, homeOb, false, primary ? 0 : 0.55);
        arriveR = FP * 1.0; speedCap = 0.35;
      } else {
        order.throttle = 0;
        if (u.reload > 40) {
          const dd = angDiff(u.heading, angleTo(u.x, u.y, myTarget.x, myTarget.y));
          order.steer = clamp(Math.round((dd / spec.turnRate) * FP), -FP, FP);
        }
      }
    } else if (!myTarget && dHome <= homeOb.radius + FP * 2) {
      // holding with nothing to shoot: slow orbit inside the radius — a parked holder is
      // a free blind-fire target for enemy artillery (mbt#1 died 160->20 parked at edgePt)
      goal = occupierGoal(u, homeOb, false, primary ? 0 : 0.55);
      arriveR = FP * 1.0;
    } else {
      goal = edgePtFor;
      arriveR = FP * 2.2;
      if (myTarget && tgtIsArmour && bal.outnumbered && dTgt < 20 && hpFrac < 0.8) reverse = true;
    }
    // v42: the defensive centre-point override must not clobber the
    // missile-survive postures (blindFar42 edge hold / soleOrbit42
    // orbit / bandFocus42) — it reset goal to the centre point
    // every tick, presenting a static designated target (house
    // random 2175734977: sole hp34 MBT eliminated at t4561).
    if (defensive && primary && !myFlankTask && !huntTgt41 && !survive41 && !blindFar42 && !soleOrbit42 && !bandFocus42 && ctx.centreState && ctx.centreState.owner === SIDE) { goal = [centre.x, centre.y]; reverse = false; }
    // v47: latched missile hunt outranks leak/edge goal capture (c76d:
    // centreLeak flickers reset the goal to [64,64] mid-close, net
    // westward progress ~0 over 400t). Scoped to no armour contact and
    // no armour in centre — a real armour leak still wins via unlatch.
    // v48 flank-finish approach: drive at the holder until band range
    // (band/orbit branches take over inside 14t via myTarget)
    if (ff48 && !myFlankTask && dTgt > 14 && !huntLatchOn47) { goal = [ff48.holder.x, ff48.holder.y]; arriveR = FP * 3.5; }
    if (huntLatchOn47 && missileTgt && ctx.enemyArmourInCentre === 0 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26)) {
      const dL47 = distT(u.x, u.y, missileTgt.x, missileTgt.y);
      if (dL47 > 22 || !missileLive27 || lineBlocked(u.x, u.y, missileTgt.x, missileTgt.y)) { goal = missileLive27 ? [missileLive27.x, missileLive27.y] : predictPos(missileTgt, Math.min(200, Math.round(dL47 * 7))); arriveR = FP * 2; reverse = false; }
    }
    if (blindSearch47) {
      const eps47 = [];
      for (const c47 of blindHit47.centers) { eps47.push(c47); eps47.push(c47 + blindHit47.half * 0.85); eps47.push(c47 - blindHit47.half * 0.85); }
      if (s.searchHitTick47 !== blindHit47.tick) { s.searchIdx47 = 0; s.searchHitTick47 = blindHit47.tick; }
      const ep47 = eps47[(s.searchIdx47 || 0) % eps47.length];
      const gx47 = blindHit47.x + Math.cos(ep47) * FP * 26, gy47 = blindHit47.y + Math.sin(ep47) * FP * 26;
      if (distT(u.x, u.y, gx47, gy47) < 3) s.searchIdx47 = (s.searchIdx47 || 0) + 1;
      goal = [gx47, gy47]; arriveR = FP * 2; reverse = false;
    }
  } else {
    moveToward(u, enemySpawnPt, FP * 4, order, {});
  }
  // v44 lane-blocked close-in: sustained shell-lane block at 12-30t
  // with a loaded gun and no volley for 120t+ means the clear-lane
  // tile is unreachable (hunter 2175734977: goal 67.6,61.9 across a
  // ridge, pbStall 331, partner died solo). Close to an 11t standoff
  // on our own bearing instead — point-blank lanes clear by geometry.
  if (myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt > 12 && dTgt <= 30 && (s.pbStall44 || 0) >= 120 && lineBlocked(u.x, u.y, myTarget.x, myTarget.y) && !huntTgt41 && !survive41 && !myFlankTask && !huntArty) {
    const d44 = Math.max(1, dist(u.x, u.y, myTarget.x, myTarget.y));
    goal = [myTarget.x + (u.x - myTarget.x) / d44 * FP * 11, myTarget.y + (u.y - myTarget.y) / d44 * FP * 11];
    arriveR = FP * 1.5; reverse = false;
  }
  // v44 sole-hull crawl escalation: sole MBT crawling (<800 speed)
  // toward a far goal for 80t+ is nav-wedged, not trading
  // (3668339987: sp369 toward centre point for 2000t). Full speed +
  // escalated A* + periodic repath; no goal change.
  if (!ctx.otherMbtAlive && goal && !huntArty && distT(u.x, u.y, goal[0], goal[1]) > 6 && Math.abs(u.speed) < 800 && u.reload === 0) {
    s.crawl45 = (s.crawl45 || 0) + 1;
    if (s.crawl45 > 80) {
      speedCap = 1; s.navEscalate = 1;
      if (s.crawl45 % 80 === 0) { s.path = null; s.lastRepath = -999; if (!repathQueue.includes(u.id)) repathQueue.push(u.id); }
    }
  } else s.crawl45 = 0;
  // v45 flank reroute: a flank-task goal whose distance has not closed
  // for 90t is nav-pocketed (dec8 g2: secondary stalled at 67,82 for
  // 300t+ en route to the APC flank; the task timed out and the APC
  // scored unopposed). Route via a centre-side waypoint first — the
  // centre corridor is the proven passable route — then resume.
  if (goal && myFlankTask && centre) {
    const gd45 = distT(u.x, u.y, goal[0], goal[1]);
    if (s.flankVia45) {
      const vd45 = distT(u.x, u.y, s.flankVia45[0], s.flankVia45[1]);
      if (vd45 <= 6 || tickNow - (s.flankViaT45 || 0) > 700) { s.flankVia45 = null; s.flankBest45 = gd45; s.flankBestT45 = tickNow; s.flankViaBest45 = null; }
      else {
        goal = s.flankVia45; arriveR = FP * 2;
        // via-leg wedge (partner hull + terrain pinch): escalate A* like
        // the arrival-struggle path does (dec8 g2: 350t oscillation at
        // 58-64,64-70 against the centre partner's hull)
        if (s.flankViaBest45 == null || vd45 < s.flankViaBest45 - 2) { s.flankViaBest45 = vd45; s.flankViaBestT45 = tickNow; }
        else if (tickNow - (s.flankViaBestT45 || 0) > 70) {
          s.flankViaBestT45 = tickNow;
          s.navEscalate = 1; s.escMinNext = 0; s.path = null; s.lastRepath = -999; s.stepGoal = null; s.viaGoal = null;
          if (!repathQueue.includes(u.id)) repathQueue.push(u.id);
          // shift the via off the partner's hull line
          if (partner41 && distT(partner41.x, partner41.y, u.x, u.y) < 14) {
            const pa45 = Math.atan2(u.y - partner41.y, u.x - partner41.x);
            s.flankVia45 = [s.flankVia45[0] + Math.cos(pa45) * FP * 4, s.flankVia45[1] + Math.sin(pa45) * FP * 4];
          }
        }
      }
    } else if (gd45 > 18) {
      if (s.flankBest45 == null || gd45 < s.flankBest45 - 1) { s.flankBest45 = gd45; s.flankBestT45 = tickNow; }
      else if (tickNow - (s.flankBestT45 || 0) > 90) {
        // east/west-first corridor: run along the centre latitude to the
        // goal's longitude, then turn in (the direct diagonal pockets in
        // the southern terrain; v44's winning route ran the corridor)
        s.flankVia45 = Math.abs(goal[1] - centre.y) > FP * 12 ? [goal[0], centre.y] : [centre.x + (goal[0] > centre.x ? FP * 12 : -FP * 12), goal[1]];
        s.flankViaT45 = tickNow;
        goal = s.flankVia45; arriveR = FP * 2;
      }
    } else { s.flankBest45 = gd45; s.flankBestT45 = tickNow; }
  } else if (!myFlankTask) { s.flankVia45 = null; s.flankBest45 = null; }
  // v45 point-blank dead-zone standoff (goal override): shells spawn at
  // hull radius+0.2t and step 3t/tick — under ~1.5t the spawn lands
  // inside the target circle and the segment test misses (522b g2: both
  // sides fired 1600t at 1.2t for zero damage). After 2 wasted volleys
  // (pbDead45), back off to 4.5t, clamped inside the centre radius.
  if (myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt < 3 && (s.pbDead45 || 0) >= 2 && !myFlankTask) {
    const ba45 = Math.atan2(u.y - myTarget.y, u.x - myTarget.x);
    let gx45 = myTarget.x + Math.cos(ba45) * FP * 4.5, gy45 = myTarget.y + Math.sin(ba45) * FP * 4.5;
    if (homeOb === centre && centre && dist(gx45, gy45, centre.x, centre.y) > centre.radius * 0.95) { const ca45 = Math.atan2(gy45 - centre.y, gx45 - centre.x); gx45 = centre.x + Math.cos(ca45) * centre.radius * 0.95; gy45 = centre.y + Math.sin(ca45) * centre.radius * 0.95; }
    goal = [gx45, gy45]; arriveR = FP * 1; reverse = true;
  }
  // v49 inside-radius nudge (MBT): parked at (r, r+4] with no armour
  // contact near = scoring nothing for free (9284 g2: both MBTs dC7,
  // score frozen 2248 for 2000t). Drive to the objective point.
  if (false && goal && homeOb && !myFlankTask && centreOpen) {
    const dH49 = dist(u.x, u.y, homeOb.x, homeOb.y);
    if (dH49 > homeOb.radius && dH49 <= homeOb.radius + FP * 4 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 20)) { goal = [homeOb.x, homeOb.y]; arriveR = FP * 0.5; reverse = false; }
  }
  if (goal && !huntArty) moveToward(u, goal, arriveR, order, { reverse, speedCap: reverse ? 0.85 : speedCap, friends, rush33: !commitPhase && homeOb === centre && !myFlankTask && (MAP.family === "city" || MAP.family === "bridge"), rush38: (s.crawl45 || 0) > 80 || screenedSearch44 || (homeOb === centre && !myFlankTask && dHome > centre.radius + FP * 18 && bal.eN === 0 && friends.some(f => f.id !== u.id && f.kind === "mbt" && (unitState.get(f.id)?.commitWaitSince || 0) > 0)) });
  // v39 (4fac g2): hull facing in the centre armour trade. Armour is
  // [20,10,4] front/side/rear vs 45-dmg shells: front hit 25, side 35,
  // rear 41. The parked enemy pair faced our approach (our shells: 25);
  // our orbit/reverse presented side+rear (their shells: 35/41) — the
  // trade was lost on facing, not dps (MBT#1 160->20 in 4 volleys,
  // MBT#2 took two 41 rear hits reversing). In the centre trade zone
  // with an armour target in range, steer the hull front toward the
  // target between volleys (turret aims independently); reversing
  // straight back with front to the threat is the same steer.
  // v43: lone-armour endgame duel also needs front facing — a
  // settled sole hull took 35/hit side hits and lost the race
  // 125->20 vs 25/hit dealt (starter 3041712678 endgame).
  // v43: a LIVE armour duel at <=16t always front-steers — the
  // memory-count scope above missed a sole duel where the dead
  // second MBT was still presumed alive (aliveArm41==2, loneArm41
  // null), leaving a stationary hull rear-on at hd145 taking
  // 41/hit (starter 1549107668).
  if (myTarget && tgtIsArmour && dTgt <= 30 && homeOb === centre && dHome <= centre.radius + FP * 4 && !huntArty && !screenedSearch44 && (Math.abs(u.speed) < 2500 || dTgt >= 10) && ((ctx.enemyArmourInCentre >= 1 && (armourMem40 >= 3 || (armourMem40 >= 2 && ctx.armourOnlySeen34 && ctx.flankLeakUnknown34))) || loneArm41 || (!partner41 && tgtLive && dTgt <= 16 && Math.abs(u.speed) < 2500) || (!partner41 && (s.ncN43 || 0) >= 40 && dTgt <= 8 && Math.abs(angDiff(u.heading, angleTo(u.x, u.y, myTarget.x, myTarget.y))) > FULL / 6))) {
    // Steer to the front-arc edge nearest the nav goal bearing: full
    // target-facing collapsed both MBTs onto one bearing line (4fac g1:
    // queue at d5/d3, rear hull lane-blocked, 1 gun effective, centre
    // contested to a hill-lock loss). Front arc is ANG_FULL/6 (60deg);
    // holding heading within 54deg of the threat keeps front armour
    // presented while the orbit geometry (and lane separation) survives.
    const tgtBear39 = angleTo(u.x, u.y, myTarget.x, myTarget.y);
    const goalBear39 = goal ? angleTo(u.x, u.y, goal[0], goal[1]) : tgtBear39;
    // v43: sole duel steers straight at the threat — the arc-edge
    // offset exists to keep a pair from queueing on one bearing;
    // solo it presents side/rear armour (starter 295853050:
    // 41-dmg rear hits lost the race at hp17 enemy).
    const off39 = loneArm41 ? 0 : clamp(angDiff(tgtBear39, goalBear39), -Math.round(FULL / 6 * 0.9), Math.round(FULL / 6 * 0.9));
    const dd39 = angDiff(u.heading, (tgtBear39 + off39) & (FULL - 1));
    order.steer = clamp(Math.round((dd39 / spec.turnRate) * FP), -FP, FP);

  }

  // weapons: fire on the move at close range (dispersion ±3.5° is acceptable inside 22
  // tiles; v3's halt-only rule left the g2 MBT with 4 shells fired before death).
  // Live contacts only — memory hunts move but do not shoot.
  const missileLive = o.contacts.find(c => c.kind === "missile") || null;
  // v7: don't fixate on a focus whose lane is forest-blocked — fall back to the best
  // contact with a clear lane (2027808452: both MBTs aimed at a missile behind forest
  // for 300t, fired nothing, and ate 132hp of missile+MBT fire at the staging band)
  // v27: the emergency hunt must not divert fire from a close armour
  // trade — hunter flips 3041712678/147926525 left the enemy MBT at
  // hp60-152 alive while our MBTs shot the missile and died.
  const closeArmourFocus27 = focus && (focus.kind === "mbt" || focus.kind === "apc") && distT(u.x, u.y, focus.x, focus.y) <= 20;
  let liveTarget = ((huntMissile || huntLatchOn47 || (emergencyHunt && !closeArmourFocus27)) && missileLive) ? missileLive : (focus && focus.kind !== "drone" ? focus : null);
  // v41: the hunt/converge target owns the turret while it is a live
  // contact (focus scoring prefers damaged hulls and would keep
  // shooting the centre trade while the hunter closes on the parked MBT)
  if (huntTgt41) { const hc41 = o.contacts.find(c => c.id === huntTgt41.id); if (hc41) liveTarget = hc41; }
  // v41 squad focus: while a hunt is on, the partner MBT also puts its
  // turret on the parked armour when in range — a solo band trade vs a
  // fresh MBT is a coin flip, a 2v1 band trade is a kill.
  else if (ctx.parkedSquad41 && (armourMem40 >= 3 || lead41 > 800) && !missileAlive41) {
    const pc41 = o.contacts.find(c => c.id === ctx.parkedSquad41.id);
    if (pc41 && distT(u.x, u.y, pc41.x, pc41.y) <= 30) liveTarget = pc41;
  }
  // v33: weapons fallback restored (ABLATION M removed). With the fallback
  // off, an MBT whose focus was out of range / lane-blocked / speed-gated
  // fired nothing even with a missile in plain sight at d20-30 (0e87 g2:
  // MBT#1 fire=0 in 1092t, missile hp90 untouched; g1 missile frozen at
  // hp10 from t1000 while MBT#6 shot the far MBT). The fallback only
  // engages when the focus is NOT fireable this tick, so it never diverts
  // from a fireable close armour trade (v27 hunter flips). Fire-on-move
  // vs missile/soft targets extends to d<26 at creep-orbit speeds
  // (dispersion ~1.5t at 25t vs a parked hp90 missile is acceptable;
  // armour trades keep the v5 gates).
  const fireable33 = (c) => {
    if (!c || c.kind === "drone") return false;
    const dd = dist(u.x, u.y, c.x, c.y);
    if (dd > spec.gun.maxRange) return false;
    const aimP = predictPos(c, Math.max(1, Math.round(dd / spec.gun.shellSpeed)));
    if (lineBlocked(u.x, u.y, aimP[0], aimP[1]) || friendlyInLane(u, aimP[0], aimP[1], friends)) return false;
    const softT = c.kind === "missile" || c.kind === "artillery";
    return Math.abs(u.speed) < 1500 || dd < FP * 16 || (dd < FP * 22 && Math.abs(u.speed) < 4500) || (softT && dd < FP * 26 && Math.abs(u.speed) < 8000);
  };
  // v48 turret pair focus: both turrets on the shared pair target
  // (ctx.pairTgt48, hysteresis pick) — turret layer only, movement
  // untouched. Lane allocation: when the PARTNER's hull blocks our
  // lane to the pair target sustained, the partner has the shot and
  // we take the next fireable armour instead of sitting silent
  // (3434 g2 MBT#1: 310t no-fire behind MBT#2's hull).
  const pairC48 = ctx.pairTgt48 ? o.contacts.find(c => c.id === ctx.pairTgt48.id) : null;
  if (pairC48 && !huntTgt41 && !huntLatchOn47 && distT(u.x, u.y, pairC48.x, pairC48.y) <= 30) {
    liveTarget = pairC48;
    const pairLaneBlk48 = shellLaneClear45(u.x, u.y, pairC48.x, pairC48.y) && friendlyInLane(u, pairC48.x, pairC48.y, friends);
    s.pairBlock48 = (pairLaneBlk48 && u.reload === 0 && !fireable33(pairC48)) ? (s.pairBlock48 || 0) + 1 : 0;
    if ((s.pairBlock48 || 0) >= 40) {
      let alt48 = null, altSc48 = -1e9;
      for (const c of o.contacts) {
        if ((c.kind !== "mbt" && c.kind !== "apc") || c.id === pairC48.id) continue;
        if (!fireable33(c)) continue;
        const sc48 = (1 - c.hpFrac / FP) * 40 - distT(u.x, u.y, c.x, c.y) * 0.3;
        if (sc48 > altSc48) { altSc48 = sc48; alt48 = c; }
      }
      if (alt48) liveTarget = alt48;
    }
  } else s.pairBlock48 = 0;
  // v43: a fireable live missile outranks a healthy armour focus
  // — focus scoring kept both turrets on the centre MBT trade
  // while the missile (50 net/hit) fired untouched (5054 live:
  // missile hp90 all game, 3x eliminated while leading). A
  // finishable close armour (v27 hunter guard) and a v41 hunt
  // target keep priority.
  // v43b: with a fireable armour focus, only the secondary
  // swings to the missile (pair dps splits: primary keeps the
  // armour trade, secondary kills the missile in 3 hits) —
  // both turrets swinging fed hunter MBTs free volleys (house
  // hunter flips). Blind fire or a finishable missile still
  // takes both turrets.
  if (missileLive && !huntTgt41 && !finishArm43 && fireable33(missileLive) && !(focus && (focus.kind === "mbt" || focus.kind === "apc") && focus.hpFrac < FP * 0.55 && distT(u.x, u.y, focus.x, focus.y) <= 20) && (!focus || !fireable33(focus) || !primary || blindActive || missileLive.hpFrac < FP * 0.55)) liveTarget = missileLive;
  // v33 refinement: the fallback engages only when the focus is out
  // of range or its lane is blocked — not when it is merely
  // speed-gated (the orbit slows and the shot comes; swinging the
  // turret to a fallback target loses the armour trade). Fallback
  // targets are missile/artillery/armour only: shells at scouts
  // during a mirror armour trade wasted reload cycles our scouts
  // did not need (starter 56502658 flipped W->L: fallback shot
  // scout#8 while both enemy MBTs stayed healthy).
  // v35: sustained lane-block fallback for armour focus. 4732 (v34 debut):
  // focus lane terrain-blocked 247t (g2 MBT#5) and friendly-blocked 100t
  // (g1 MBT#2, own MBT#1 hull) while the other enemy MBT stood in range —
  // the v33 refinement (armour focus lane-blocked = wait, hulls move) never
  // released, MBTs fired 2-4 shells/game and lost the trade to 2 MBT +
  // an unseen missile (sensor 20t < missile standoff ~21t, 0 contact ticks).
  // Cumulative counter (laneBlockN pattern: +1 blocked / -2 clear, cap 80)
  // on the pre-fallback liveTarget lane; at >=30 the fallback below may
  // swing to another armour/missile contact with a clear lane. Short
  // blocks (<30t) keep v33 behaviour (brawler 774553834 volley protection);
  // turret swing is ~8t at 90deg/s, cheap against 88-247t blocks.
  {
    let blk35 = false;
    if (liveTarget && dist(u.x, u.y, liveTarget.x, liveTarget.y) <= spec.gun.maxRange) {
      const aimP35 = predictPos(liveTarget, Math.max(1, Math.round(dist(u.x, u.y, liveTarget.x, liveTarget.y) / spec.gun.shellSpeed)));
      blk35 = lineBlocked(u.x, u.y, aimP35[0], aimP35[1]) || friendlyInLane(u, aimP35[0], aimP35[1], friends);
    }
    s.laneBlk35 = blk35 ? Math.min(80, (s.laneBlk35 || 0) + 1) : Math.max(0, (s.laneBlk35 || 0) - 2);
  }
  const focusBlocked33 = (() => {
    if (!liveTarget) return true;
    const dd = dist(u.x, u.y, liveTarget.x, liveTarget.y);
    if (dd > spec.gun.maxRange) return true;
    // v35 sustained-block fallback: armour focus only, and only to a
    // missile/artillery contact (4732: focus MBT lane forest-blocked
    // 100-247t while a fireable soft target existed). Swinging between
    // armour targets splits focus fire and loses volley cycles
    // (brawler 3964193037, hunter 2654435761 flipped on armour swings).

    // lane-blocked fallback only vs a missile/artillery focus (the
    // v7 forest case): an armour focus blocked for a few ticks clears
    // as hulls move, and swinging the turret to a fallback target
    // loses volley cycles in the armour trade (brawler 774553834
    // endgame flipped on a lost volley).
    if (liveTarget.kind !== "missile" && liveTarget.kind !== "artillery") return false;
    const aimP = predictPos(liveTarget, Math.max(1, Math.round(dd / spec.gun.shellSpeed)));
    return lineBlocked(u.x, u.y, aimP[0], aimP[1]) || friendlyInLane(u, aimP[0], aimP[1], friends);
  })();
  if (focusBlocked33) {
    let fb = null, fbScore = -1e9;
    for (const c of o.contacts) {
      if (c.kind !== "missile" && c.kind !== "artillery" && c.kind !== "mbt" && c.kind !== "apc") continue;
      // v48: pair focus owns the turret — fallback must not swing to a
      // second armour while the pair target is our liveTarget
      if (pairC48 && liveTarget && liveTarget.id === pairC48.id && (c.kind === "mbt" || c.kind === "apc") && c.id !== pairC48.id) continue;
      if (!fireable33(c)) continue;
      let sc = c.kind === "missile" ? 40 : c.kind === "artillery" ? 25 : (c.hpFrac < FP * 0.55 ? 30 : 20);
      sc += (1 - c.hpFrac / FP) * 20 - distT(u.x, u.y, c.x, c.y) * 0.2;
      if (sc > fbScore) { fbScore = sc; fb = c; }
    }
    if (fb) liveTarget = fb;
  }
  // v46 hunt-turret release (7d85 g1): the parked-armour hunt owned both
  // turrets for ~340t while a point-blank armour focus (hp6 at 2-5t) went
  // unshot — the hunt target was sustained-unfireable (range/speed/friendly
  // scout beyond it), the armour fallback refuses armour swings, and
  // memory-fire stayed gated off because pbStallNoLive never accumulates
  // while a liveTarget exists. After a sustained no-fire stall, release
  // the turret to the point-blank armour focus. Scoped to hunt capture
  // only; normal armour-focus trades (liveTarget === focus) untouched.
  if (liveTarget && ((huntTgt41 && liveTarget.id === huntTgt41.id) || (ctx.parkedSquad41 && liveTarget.id === ctx.parkedSquad41.id)) && focus && focus.id !== liveTarget.id && (focus.kind === "mbt" || focus.kind === "apc") && distT(u.x, u.y, focus.x, focus.y) <= 14 && (s.pbStall44 || 0) >= 45 && !fireable33(liveTarget)) liveTarget = focus;
  // turret pre-aim at a memory target in band: when contact flickers back through
  // forest, the turret is already aligned instead of 13 degrees off (3041712678)
  if (!liveTarget && myTarget && dTgt <= 30) order.aimAt = [Math.round(myTarget.x), Math.round(myTarget.y)];
  if (liveTarget) {
    const d = dist(u.x, u.y, liveTarget.x, liveTarget.y);
    const flight = Math.max(1, Math.round(d / spec.gun.shellSpeed));
    const aim = predictPos(liveTarget, flight);
    order.aimAt = [Math.round(aim[0]), Math.round(aim[1])];
    // sim rotates turret toward aimAt before the fire aim-check and
    // refusals cost no reload; at point blank the pre-rotation gate
    // wasted volleys (2563011894 ad34@dT1.2). Widen only <=12t.
    const aligned = Math.abs(angDiff(u.turret, angleTo(u.x, u.y, aim[0], aim[1]))) <= (d <= FP * 12 ? spec.turretRate + spec.gun.aimTolerance : spec.gun.aimTolerance);
    const steady = Math.abs(u.speed) < 1500;
    // v5: creep-orbit speeds (<4500 FP ≈ 0.07 t/t) still fire inside 22 tiles — s3 move
    // dispersion ±3.5° is ~1.3 tiles at 22t, inside splash+radius; full-speed fire <16t
    const softTgt33 = liveTarget.kind === "missile" || liveTarget.kind === "artillery";
    // v36: while actively hunting this missile, the soft-target
    // fire-on-move envelope extends to the full 30t gun range
    // (b43a: contact windows sat at d26-30, just outside the d<26
    // gate; dispersion ~1.8t at 28t vs a parked hp90 missile is
    // acceptable, and the hunt settle above bleeds speed anyway).
    const huntFire36 = softTgt33 && (huntMissile || emergencyHunt || huntLatchOn47) && (armourFree || huntLatchOn47) && d < FP * 30 && Math.abs(u.speed) < 8000;
    if (u.reload === 0 && u.ammo !== 0 && aligned && d <= spec.gun.maxRange && (steady || d < FP * 16 || (d < FP * 22 && Math.abs(u.speed) < 4500) || (softTgt33 && d < FP * 26 && Math.abs(u.speed) < 8000) || huntFire36)) {
      // v45b: live fire uses the union lane check (never fires less than
      // v44; shell-clear lip shots are added). Strict shell-only gating
      // starved volleys vs low soft targets (house hunter bisect).
      // v49: vs ARMOUR the union wastes the 18-round magazine — shells
      // the sight-line clears but the shell z-line eats die on terrain
      // (9284 g2: both MBTs dry by t3000 band-firing APC#7 at 25t,
      // shellClr=0/lineBlk=0 for 1000t). Armour fire needs the shell
      // lane, except point-blank (<16t) or a desperate stall; soft
      // targets keep the union exactly.
      const armourTgt49 = liveTarget.kind === "mbt" || liveTarget.kind === "apc";
      const laneOk49 = shellLaneClear45(u.x, u.y, aim[0], aim[1]) || (!lineBlocked(u.x, u.y, aim[0], aim[1]) && (!armourTgt49 || d < FP * 16 || (s.pbStall44 || 0) >= 60));
      if (laneOk49 && !friendlyLaneBlock45(u, aim[0], aim[1], friends, R.units[liveTarget.kind].radius, s.pbStall44 || 0)) {
        order.fire = [Math.round(aim[0]), Math.round(aim[1])];
        s.sidestepUntil = tickNow + 36;
        s.sidestepDir = -(s.sidestepDir || 1);
      }
    }
  }
  // v44 memory-finish fire: a finishable armour memory (<=25hp, one
  // shell) at point blank with no live contact (forest sensor cut)
  // must still be shot — the turret pre-aim already tracks it, and
  // the shell passes <4 forest tiles (hunter 1788458060s1: MBT hp5
  // hidden 5t away for 200t while the sole hull traded the missile).
  // Overrides a non-finishable missile liveTarget; a finishable
  // missile keeps priority.
  if (!order.fire && u.reload === 0 && u.ammo !== 0 && !ctx.otherMbtAlive && liveTarget && liveTarget.kind === "missile" && liveTarget.hpFrac > FP * 0.5 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && myTarget.hpFrac > 0 && myTarget.hpFrac <= FP * 0.16 && dTgt <= 10 && tickNow - myTarget.last < 250 && Math.abs(u.speed) < 4500) {
    const mfFlight44 = Math.max(1, Math.round(dist(u.x, u.y, myTarget.x, myTarget.y) / spec.gun.shellSpeed));
    const mfAim44 = predictPos(myTarget, mfFlight44);
    order.aimAt = [Math.round(mfAim44[0]), Math.round(mfAim44[1])];
    if (Math.abs(angDiff(u.turret, angleTo(u.x, u.y, mfAim44[0], mfAim44[1]))) <= spec.gun.aimTolerance && (shellLaneClear45(u.x, u.y, mfAim44[0], mfAim44[1]) || !lineBlocked(u.x, u.y, mfAim44[0], mfAim44[1])) && !friendlyLaneBlock45(u, mfAim44[0], mfAim44[1], friends, R.units[myTarget.kind].radius, s.pbStall44 || 0)) {
      order.fire = [Math.round(mfAim44[0]), Math.round(mfAim44[1])];
    }
  }
  // v44 memory-fire (narrowed): armour memory at point blank with
  // NO live contact sustained (Urban LOS lip asymmetry: low hull
  // cannot see the high holder 1-7t away, holder 2710938419) and
  // the target was parked at last contact — the shell line (+5->+3)
  // rides above the sight line (+5->+2), so memory shots land
  // where vision cannot. Parked+stall gates keep shells off
  // moving brawler memories (bisect: broad version broke 5 seeds).
  // v45 widened (3257 g2 sole-hull hover: dTgt 5-9t, age to 239, deep-lip
  // lineBlocked veto, stall to 274 — zero shells). Shell-lane check replaces
  // lineBlocked; parked memories stay fireable to 400t; also fires when a
  // live target's shell lane is sustained-blocked but this memory's is clear.
  if (!order.fire && u.reload === 0 && u.ammo !== 0 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt <= 14 && tickNow - myTarget.last <= ((myTarget.speed || 0) < 2500 ? 400 : 150) && (myTarget.speed || 0) < 2500 && (s.pbStallNoLive44 || 0) >= (armourMem40 >= 2 ? 20 : 30) && !ctx.missileThreat && Math.abs(u.speed) < 6000 && (!liveTarget || ((s.laneBlk35 || 0) >= 30 && liveTarget.id !== myTarget.id && !shellLaneClear45(u.x, u.y, liveTarget.x, liveTarget.y)))) {
    const mfFlight45 = Math.max(1, Math.round(dist(u.x, u.y, myTarget.x, myTarget.y) / spec.gun.shellSpeed));
    const mfAim45 = predictPos(myTarget, mfFlight45);
    order.aimAt = [Math.round(mfAim45[0]), Math.round(mfAim45[1])];
    if (Math.abs(angDiff(u.turret, angleTo(u.x, u.y, mfAim45[0], mfAim45[1]))) <= spec.turretRate + spec.gun.aimTolerance && shellLaneClear45(u.x, u.y, mfAim45[0], mfAim45[1]) && !friendlyLaneBlock45(u, mfAim45[0], mfAim45[1], friends, R.units[myTarget.kind].radius, s.pbStall44 || 0)) {
      order.fire = [Math.round(mfAim45[0]), Math.round(mfAim45[1])];
    }
  }
  // v44 point-blank fire-stall tracker: live target in range, gun
  // loaded, yet no fire order (alignment/friendly-lane deadlock at
  // 2-9t — brawler 2084311110: pair static 250t, zero volleys)
  // v45 pbDead45: count volleys fired at <3t with no observed target hp
  // drop since (point-blank dead-zone evidence); reset on damage/range.
  if (myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc")) {
    if (s.pbDeadId45 !== myTarget.id) { s.pbDeadId45 = myTarget.id; s.pbDead45 = 0; s.pbDeadHp45 = myTarget.hpFrac; }
    if (myTarget.hpFrac < (s.pbDeadHp45 ?? myTarget.hpFrac)) { s.pbDead45 = 0; s.pbDeadHp45 = myTarget.hpFrac; }
    if (order.fire && dTgt < 3) s.pbDead45 = (s.pbDead45 || 0) + 1;
    if (dTgt >= 3.5) s.pbDead45 = 0;
  } else { s.pbDead45 = 0; s.pbDeadId45 = null; }
  if (order.fire && s.finishLatch46 && myTarget && myTarget.id === s.finishLatch46.id) s.latchFired46 = s.finishLatch46.id;
  if (myTarget && dTgt <= 30 && u.reload === 0 && !order.fire) s.pbStall44 = (s.pbStall44 || 0) + 1; else s.pbStall44 = 0;
  // v48 lane-stall tracker: raw armour contact in gun range but no
  // shell-lane-clear target — target selection drops lane-blocked armour,
  // so myTarget-keyed stalls never arm (4d4e g1: MBT#5 sat 200t+ at
  // 10.6t from 3 MBTs, turret static, never fired while partner died).
  {
    // v48 lane-stall tracker: raw armour contact in gun range but no
    // shell-lane-clear target — target selection drops lane-blocked
    // armour, so myTarget-keyed stalls never arm (4d4e g1: MBT#5 sat
    // 200t+ at 10.6t from 3 MBTs, turret static, never fired while
    // partner died).
    // v48b: tracker arms on fresh armour memory too (contact flicker
    // stalls — daf1 g2 trade) and reads fireability through the real
    // fire gate (union lane + friendlyLaneBlock45); the hop branch
    // itself stays contact-scoped (brawler volley protection).
    const armNear48 = o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 20) || ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 150 && distT(u.x, u.y, m.x, m.y) <= 20);
    const fireable48 = u.reload === 0 && (armNear48 || (s.laneStall48 || 0) > 0) && o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 30 && (shellLaneClear45(u.x, u.y, c.x, c.y) || !lineBlocked(u.x, u.y, c.x, c.y)) && !friendlyLaneBlock45(u, c.x, c.y, friends, R.units[c.kind].radius, s.laneStall48 || 0));
    if (armNear48 && !fireable48 && u.reload === 0 && !order.fire && !huntMissile && !huntLatchOn47 && !emergencyHunt) s.laneStall48 = (s.laneStall48 || 0) + dt49; // v49: wall-rate under dropped ticks
    else if (fireable48 || order.fire) s.laneStall48 = 0;
  }
  // v46 blind-stall tracker: point-blank armour memory unseen for a
  // sustained stretch (smoke/lip blindness) — counts through reloads and
  // memory volleys (pbStall resets on both, so the crest reposition never
  // armed in 7d85 g1's blind phase); resets the tick contact returns.
  const blindArm46 = myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt <= 14 && !o.contacts.some(c => c.id === myTarget.id) && tickNow - myTarget.last >= 60;
  s.blindStall46 = blindArm46 ? (s.blindStall46 || 0) + 1 : 0;
  s.liveStreak44 = liveTarget ? (s.liveStreak44 || 0) + 1 : 0;
  if (myTarget && dTgt <= 30 && u.reload === 0 && !order.fire && !liveTarget) s.pbStallNoLive44 = (s.pbStallNoLive44 || 0) + 1; else if (order.fire) s.pbStallNoLive44 = 0;
}

function artyLogic(u, order, ctx) {
  const { o, focus, memList, centre, centreLeak, leaks, hpFrac, friends, mbt, missileMem, missileThreat } = ctx;
  const spec = R.units.artillery;
  // resupply: proactive at <=2 shells when centre is not leaking (only 10 shells carried)
  if (u.ammo === 0 || (u.ammo <= 2 && !centreLeak)) {
    const arrived = moveToward(u, spawnPt, FP * 1.5, order, {});
    if (arrived) order.throttle = 0;
    const near = o.contacts.find(c => distT(u.x, u.y, c.x, c.y) <= 8);
    if (near && u.reload2 === 0) order.fire = true;
    if (u.ammo === 0) return;
  }
  // pick shell target: prefer slow/parked high-threat enemies; parked holders trusted to
  // 600 ticks of memory (they barely move; v3 dropped them at 320 and went blind)
  let tgt = null, bs = -1;
  const consider = (c, age) => {
    let s = threatOf(c.kind) + (1 - c.hpFrac / FP) * 20 - age * 0.08;
    if (c.speed < 2500) s += 26; else if (c.speed < 8000) s += 10;
    if (c.kind === "missile") s += 8;
    for (const ob of objectives) if (dist(c.x, c.y, ob.x, ob.y) <= ob.radius + FP * 2) s += 18;
    if (s > bs) { bs = s; tgt = c; }
  };
  for (const c of o.contacts) consider(c, 0);
  for (const m of memList) { const age = tickNow - m.last; if (age <= (m.speed < 2500 ? 600 : 140)) consider(m, age); }
  if (!tgt) tgt = focus;

  // v4 ring-kite: hold a ring 27-36 tiles from centre on our hemisphere. Artillery (0.10
  // tiles/tick) cannot outrun an MBT (0.175) in a straight line (g2: hunted down at dC58),
  // so when armour closes in, kite TANGENTIALLY around centre toward friendly support,
  // staying in shell range of the point instead of fleeing to the map edge.
  const ref = centre || { x: enemySpawnPt[0], y: enemySpawnPt[1] };
  const dC = distT(u.x, u.y, ref.x, ref.y);
  let threat = null, dThreat = 999;
  for (const m of memList) {
    if (tickNow - m.last > 200) continue;
    if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile" && m.kind !== "scout") continue;
    const d = distT(u.x, u.y, m.x, m.y);
    if (d < dThreat) { dThreat = d; threat = m; }
  }
  const ringPt = (angOff) => {
    const base = angleTo(ref.x, ref.y, u.x, u.y);
    const a = (base + angOff) & (FULL - 1);
    const rad = (a / FULL) * 2 * Math.PI;
    return [ref.x + Math.cos(rad) * FP * 31, ref.y + Math.sin(rad) * FP * 31];
  };
  if (threat && dThreat < 26) {
    // tangential kite: rotate around centre away from the threat, biased toward our MBT
    const toThreat = angleTo(ref.x, ref.y, threat.x, threat.y);
    const mine = angleTo(ref.x, ref.y, u.x, u.y);
    let dir = angDiff(mine, toThreat) >= 0 ? -1 : 1; // rotate away from threat bearing
    if (mbt) {
      const toMbt = angleTo(ref.x, ref.y, mbt.x, mbt.y);
      if (Math.abs(angDiff(mine, toMbt)) < Math.abs(angDiff(mine, (mine + dir * 500) & (FULL - 1)))) dir = angDiff(mine, toMbt) >= 0 ? 1 : -1;
    }
    moveToward(u, ringPt(dir * 520), FP * 1.5, order, {});
  } else if (missileThreat && missileMem && distT(u.x, u.y, missileMem.x, missileMem.y) < 43) {
    const away = angleTo(missileMem.x, missileMem.y, u.x, u.y);
    const rad = (away / FULL) * 2 * Math.PI;
    moveToward(u, [u.x + Math.cos(rad) * FP * 12, u.y + Math.sin(rad) * FP * 12], FP, order, {});
  } else if (dC < 25) {
    moveToward(u, ringPt(0), FP * 1.5, order, {});
  } else if (dC > 38) {
    moveToward(u, ringPt(0), FP * 1.5, order, {});
  } else {
    order.throttle = 0;
  }
  // fire on target
  if (tgt && u.reload === 0 && u.ammo !== 0) {
    const d = dist(u.x, u.y, tgt.x, tgt.y);
    const flight = Math.round(2 * R.tickHz + (d / FP) * (R.tickHz * 0.05));
    let aim = predictPos(tgt, flight);
    for (const c of o.contacts) {
      if (c.id !== tgt.id && dist(c.x, c.y, tgt.x, tgt.y) < FP * 3.5) { aim = [(aim[0] + c.x) / 2, (aim[1] + c.y) / 2]; break; }
    }
    const dAim = dist(u.x, u.y, aim[0], aim[1]);
    if (dAim >= spec.gun.minRange && dAim <= spec.gun.maxRange) {
      const splashR = spec.gun.splash + FP * 1.2;
      const friendClose = friends.some(f => f.id !== u.id && dist(f.x, f.y, aim[0], aim[1]) < splashR);
      if (!friendClose) order.fire = [Math.round(aim[0]), Math.round(aim[1])];
    }
  }
  // v4 sweeping blind fire: ownership is always observed, so a sole-held point has a holder
  // near its centre. The holder orbits the radius edge (g1: dC5-9, hp frozen 120 while our
  // fixed-offset shells all missed), so sweep aim points across the disc shell by shell.
  if (!order.fire && u.reload === 0 && u.ammo !== 0 && leaks && leaks.length) {
    const leak = leaks[0];
    const ob = leak.ob;
    if (leak.rate >= 2 || u.ammo > 4) {
      const ea = angleTo(ob.x, ob.y, enemySpawnPt[0], enemySpawnPt[1]);
      const pts = [0, 0.5, -0.5, 0.9, -0.9].map(k => {
        const a = ea + Math.round(k * FULL / (2 * Math.PI) * 2.2);
        const rad = (a / FULL) * 2 * Math.PI;
        const rr = k === 0 ? 0 : ob.radius * 0.62;
        return [ob.x + Math.cos(rad) * rr, ob.y + Math.sin(rad) * rr];
      });
      const aim = pts[blindShells % pts.length];
      const dAim = dist(u.x, u.y, aim[0], aim[1]);
      if (dAim >= spec.gun.minRange && dAim <= spec.gun.maxRange) {
        const splashR = spec.gun.splash + FP * 1.6;
        const friendClose = friends.some(f => f.id !== u.id && dist(f.x, f.y, aim[0], aim[1]) < splashR);
        if (!friendClose) { order.fire = [Math.round(aim[0]), Math.round(aim[1])]; blindShells++; }
      }
    }
  }
  // MG vs close drone/scout
  const close = o.contacts.find(c => distT(u.x, u.y, c.x, c.y) <= 8);
  if (close && u.reload2 === 0 && !order.fire) {
    const dd = angDiff(u.heading, angleTo(u.x, u.y, close.x, close.y));
    order.steer = clamp(Math.round((dd / spec.turnRate) * FP), -FP, FP);
    if (Math.abs(dd) < 200) order.fire = true;
  }
}

function occupierGoal(u, ob, threatened, angOff, fracOverride) {
  // orbit INSIDE the radius on the own-side hemisphere: contests/holds the point while
  // presenting a moving target. Sweep + radius both oscillate on incommensurate periods
  // so artillery lead-prediction (linear) keeps missing. Threatened occupiers hug the
  // own-side edge (still inside). v7: angOff separates paired MBT orbits (secondary
  // +0.55 rad) so the rear MBT's firing lane is not chronically blocked by the front one.
  const sweep = Math.sin(tickNow / 41 + (u.id % 3)) * (threatened ? 0.4 : 0.8);
  const a = ob.edgeAng + Math.round(((angOff || 0) + sweep) * (FULL / (2 * Math.PI)));
  const rad = (a / FULL) * 2 * Math.PI;
  // v49: cap frac at 0.8 — 0.92r goals + arriveR 1.0 parked hulls at dC6.5-7
  // (outside the 6t radius, scoring nothing: 9284 g2 frozen at 2248).
  const frac = fracOverride !== undefined ? fracOverride : threatened ? 0.85 : 0.55 + Math.sin(tickNow / 67 + u.id) * 0.22;
  return [ob.x + Math.cos(rad) * ob.radius * frac, ob.y + Math.sin(rad) * ob.radius * frac];
}

function scoutWeapons(u, order, ctx, tgt) {
  const { o, focus, friends } = ctx;
  const spec = R.units.scout;
  const shootTgt = tgt || focus;
  if (!shootTgt) return;
  const d = dist(u.x, u.y, shootTgt.x, shootTgt.y);
  const flight = Math.max(1, Math.round(d / spec.gun.shellSpeed));
  const aim = predictPos(shootTgt, flight);
  const frontal = Math.abs(angDiff(shootTgt.heading, angleTo(shootTgt.x, shootTgt.y, u.x, u.y))) < 700;
  const badMatch = (shootTgt.kind === "mbt" || shootTgt.kind === "apc") && frontal && shootTgt.hpFrac > FP * 0.25 && d > FP * 7;
  if (badMatch) return;
  const dd = angDiff(u.heading, angleTo(u.x, u.y, aim[0], aim[1]));
  // hull-aim steering must not fight navigation at obstacle corners (3817468688: scout
  // wedged 3000t at a water corner — weapons kept steering it into the bank while nav
  // routed around). Recently-blocked hulls keep nav steering; fire still checks alignment.
  if (tickNow - (st(u).lastBlockedTick || -999) >= 40) order.steer = clamp(Math.round((dd / spec.turnRate) * FP), -FP, FP);
  order.aimAt = [Math.round(aim[0]), Math.round(aim[1])];
  if (u.reload === 0 && d <= spec.gun.maxRange && Math.abs(dd) <= 90) {
    if (!lineBlocked(u.x, u.y, aim[0], aim[1]) && !friendlyInLane(u, aim[0], aim[1], friends)) {
      order.fire = [Math.round(aim[0]), Math.round(aim[1])];
    }
  }
}

function pickScoutTarget(u, ctx) {
  const { o } = ctx;
  const drone = o.contacts.find(c => c.kind === "drone" && distT(u.x, u.y, c.x, c.y) <= 22);
  if (drone) return drone;
  let tgt = null, bs = -1;
  for (const c of o.contacts) {
    const d = distT(u.x, u.y, c.x, c.y);
    if (d > 30) continue;
    const soft = { artillery: 30, missile: 28, scout: 24, drone: 26, engineer: 18, apc: 12, mbt: 8 }[c.kind] || 10;
    const s = soft + (1 - c.hpFrac / FP) * 30 - d * 0.4;
    if (s > bs) { bs = s; tgt = c; }
  }
  return tgt;
}

function scoutLogic(u, order, ctx) {
  const { o, centre, centreOpen, hpFrac, friends, mbt, duty, enemyArmorNear, armorCountNear, defensive, missileThreat, droneThreat } = ctx;
  const nearFlank = nearFlankIdx >= 0 ? objectives[nearFlankIdx] : null;
  const farFlank = farFlankIdx >= 0 ? objectives[farFlankIdx] : null;
  const stObj = (i) => (o.objectives || [])[i];
  const tgt = pickScoutTarget(u, ctx);
  // v48 flank finish (scout dispatch): weapons + goal own the holder
  const ffScout48 = (ctx.flankFinish48 && ctx.flankFinish48.unitId === u.id) ? ctx.flankFinish48 : null;
  const tgtEff48 = ffScout48 ? (o.contacts.find(c => c.id === ffScout48.holder.id) || tgt) : tgt;
  let goal = null, arriveR = FP * 1.2, fleeing = false;

  const myFlankTask = (ctx.flankTasks || []).find(t => t.unitId === u.id) || null;
  // v49: duty-flank and pre-open centre-duty scouts are flank-bound in transit
  // too — without flankNav the plain 0.8t tile-centre capture corner-slides
  // (eb5a g1 flank scout pi stuck at 1 for 150t, o1 never taken).
  st(u).flankNav = (myFlankTask || duty === "flank") ? 1 : 0;
  // v23 flank-scout break-off (1bad 3-MBT draft): the flank-duty scout drove
  // head-on into a 3-MBT mass on approach and died in 2 ticks (60hp, 41-45dmg
  // per MBT hit) at t245/t366, before centre even opened. Scout sensor (30)
  // sees the mass before MBT sensors (20) see the scout, and the scout outruns
  // MBTs (6 vs 3.5 t/s) — break off to a 26t standoff vs 2+ armour, or after
  // taking one hit vs a lone holder with no friendly MBT near. A tasked pair
  // scout with its MBT partner within 18t keeps contesting (cb54 pair kill).
  const flankThreatOf = (ob) => {
    let n = 0, nearestD = 999, nearest = null, hpSum = 0, nearScoutN = 0;
    for (const m of ctx.memList) {
      if (tickNow - m.last > 240 || (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile")) continue;
      if (dist(m.x, m.y, ob.x, ob.y) <= ob.radius + FP * 16) { n++; hpSum += m.hpFrac / FP; }
      const dd = distT(u.x, u.y, m.x, m.y);
      if (dd <= 28) nearScoutN++;
      if (dd < nearestD) { nearestD = dd; nearest = m; }
    }
    return { n, nearestD, nearest, hpSum, nearScoutN };
  };
  const mbtNearMe = friends.some(f => (f.kind === "mbt" || f.kind === "apc") && distT(u.x, u.y, f.x, f.y) <= 14);
  const mbtNearOb = (ob) => friends.some(f => (f.kind === "mbt" || f.kind === "apc") && dist(f.x, f.y, ob.x, ob.y) <= FP * 22);
  const standoffPt = (ob, th) => {
    const cx = centre ? centre.x : u.x, cy = centre ? centre.y : u.y;
    if (th.nearest) {
      const a = angleTo(th.nearest.x, th.nearest.y, cx, cy);
      const rad = (a / FULL) * 2 * Math.PI;
      return [th.nearest.x + Math.cos(rad) * FP * 26, th.nearest.y + Math.sin(rad) * FP * 26];
    }
    const a = angleTo(ob.x, ob.y, cx, cy);
    const rad = (a / FULL) * 2 * Math.PI;
    return [ob.x + Math.cos(rad) * (ob.radius + FP * 12), ob.y + Math.sin(rad) * (ob.radius + FP * 12)];
  };
  const flankBreakOff = (ob) => {
    // pair support counts only when the MBT is actually at the flank contest,
    // not merely staging within 18t of the scout (1bad g2: mbt#4 staged 16t
    // south, never fired in support, and the mass killed the scout at t245)
    if (mbtNearMe && mbtNearOb(ob)) return null;
    // v33: a pair scout whose MBT partner is tasked to this flank and
    // closing (<=36t) does not break off — the pair sync-wait below
    // holds it at radius+10 until the partner arrives, then both
    // enter. Breaking off here restarted the dispatch->retreat->
    // blacklist cycle (9adc g1). A partner farther than 36t is not
    // closing support; the mass break-off still applies.
    const partnerBO33 = myFlankTask && myFlankTask.partnerId != null ? friends.find(f => f.id === myFlankTask.partnerId) : null;
    if (partnerBO33 && (partnerBO33.kind === "mbt" || partnerBO33.kind === "apc") && (ctx.flankTasks || []).some(t => t.unitId === partnerBO33.id && t.idx === myFlankTask.idx) && dist(partnerBO33.x, partnerBO33.y, ob.x, ob.y) <= FP * 36) return null;
    const th = flankThreatOf(ob);
    if (th.n >= 2) return th;
    // v26: the nearScoutN clause counted armour near the SCOUT anywhere — a
    // relief scout transiting past a contested centre (2 enemy MBTs at centre,
    // 16-21t away) broke off forever to a centre-side standoff and never
    // arrived (83ba g1: tasked t900, dF1 stuck 26-40 for 800t+). Armour near
    // the scout only breaks the contest off when it is also near the flank
    // (mass converging on the contest) or the scout is already in the flank
    // approach zone; far transit past centre armour is survivable (scout
    // sensor 30 > MBT 20, and the MBTs are busy with our centre units).
    // v26: nearScoutN break-off skipped for TASKED scouts (83ba g1: relief
    // scout transiting past 2 centre MBTs broke off forever; after arrival
    // the same centre armour at 19-25t re-triggered it at the flank edge).
    // Armour near a tasked scout but not at its flank (th.n counts
    // radius+16) is centre armour; a mass AT the flank still breaks it off
    // via th.n>=2 above. Untasked duty/last-stand scouts keep the v23
    // clause (starter seed 1549107668: duty scout's standoff survival
    // decided the endgame — removing the clause flipped it W->L).
    if (!myFlankTask && th.nearScoutN >= 2 && th.nearestD < 20) return th;
    if (th.n === 1 && !mbtNearOb(ob) && hpFrac < 0.5 && th.hpSum > 0.3) return th;
    // v36: a drone-spotted missile one-shots a full-hp scout (70dmg
    // vs 60hp) — the hpFrac<0.5 clause above never fires in time.
    // Armour-free missile draft + drone threat + missile within
    // lock range (40t): break off toward centre/MBT cover now.
    const armourFreeBO36 = !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400);
    if (armourFreeBO36 && droneThreat && th.nearest && th.nearest.kind === "missile" && th.nearestD < 40) return th;
    return null;
  };
  // v42: blind fire overrides flank duty — a flank-scoring scout
  // (a359 scout#7 sat on flank#2 for 1600t) cannot watch both MBTs
  // die to drone-spotted volleys. Killing/driving off the drone
  // breaks the lock; the flank task re-dispatches afterwards.
  const droneC42 = o.contacts.find(c => c.kind === "drone" && distT(u.x, u.y, c.x, c.y) <= 44) || ctx.memList.filter(m => m.kind === "drone" && tickNow - m.last < 300).sort((a, b) => distT(u.x, u.y, a.x, a.y) - distT(u.x, u.y, b.x, b.y))[0] || null;
  // v42 scope (house hunter 147926525): the armour-cover read
  // cannot see an unaccounted enemy MBT — the hunt pulled the
  // flank scout through the centre (usIn=true), the MBT pair
  // committed early into a parked MBT+missile grind, and both
  // died. Same draft gate as the blind search: hunt only when
  // the draft is accounted or the picture is pure missile+drone.
  const huntDraftOk42 = ctx.draftOk44;
  // v42 scope (house hunter 3041712678): the hunt drives the scout
  // through the drone's neighbourhood — with a live enemy MBT parked
  // ~10t from the drone, the scout died en route (t679) and the
  // endgame collapsed. Only hunt when no live armour covers the
  // drone (memory <400t within 30t) and none is near the scout.
  const droneHunt42 = !!(blindFire && huntDraftOk42 && tickNow - blindFire.tick < 700 && hpFrac > 0.3 && droneC42 && centre && ctx.enemyArmourInCentre === 0 && friends.some(f => (f.kind === "mbt" || f.kind === "apc") && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 2) && !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && distT(droneC42.x, droneC42.y, m.x, m.y) <= 30) && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26));
  if (droneHunt42) {
    goal = predictPos(droneC42, 18); arriveR = FP * 5;
  } else if (myFlankTask) {
    // v9 flank contest (scout): edge-hug inside the flank radius — entering stops
    // the holder's scoring immediately; 0.92r keeps max distance from the APC's
    // gun while the MG trades. Assignment clears centrally on centre emergency,
    // so this never starves a leaking centre (handover family stays centre-first).
    const ob = objectives[myFlankTask.idx];
    const boT = ob ? flankBreakOff(ob) : null;
    if (ob && boT) {
      goal = standoffPt(ob, boT); arriveR = FP * 2;
      if (boT.nearestD < 20) fleeing = true;
      const sB = st(u);
      if (!sB.boEscAt || tickNow - sB.boEscAt > 300) { sB.boEscAt = tickNow; sB.navEscalate = 1; sB.path = null; sB.lastRepath = -999; sB.stepGoal = null; sB.viaGoal = null; if (!repathQueue.includes(u.id)) repathQueue.push(u.id); }
    } else if (ob) {
      // v13: drive at the objective CENTRE until inside the radius, edge-hug
      // sweep only once in — chasing the sweeping 0.92r goal from outside a
      // rock-walled flank lagged permanently at 10-14t and the contest never
      // registered (m_36135186545f g1 t3550-4200, flank#1 rock ring).
      const dObT = distT(u.x, u.y, ob.x, ob.y);
      // v33 pair sync-wait: a pair scout outruns its MBT partner (6 vs
      // 3.5 t/s), arrives alone vs the armour pair, flankBreakOff
      // retreats it to a 26t standoff, and the nav-fail deadline
      // blacklists it — 9adc g1 cycled dispatch->breakoff->blacklist
      // for 2000t+ while F2 leaked 4506. While the MBT partner is
      // tasked to this flank and still closing (>18t out), the scout
      // waits at a radius+10 own-side standoff instead of entering or
      // retreating; the pair enters together. The task deadline
      // extends while the partner closes (validity code).
      const partner33 = myFlankTask.partnerId != null ? friends.find(f => f.id === myFlankTask.partnerId) : null;
      const pairWait33 = partner33 && (partner33.kind === "mbt" || partner33.kind === "apc") && (ctx.flankTasks || []).some(t => t.unitId === partner33.id && t.idx === myFlankTask.idx) && distT(partner33.x, partner33.y, ob.x, ob.y) > 18 && dObT <= ob.radius / FP + 12;
      if (pairWait33) {
        const a33 = angleTo(ob.x, ob.y, centre ? centre.x : u.x, centre ? centre.y : u.y);
        const rad33 = (a33 / FULL) * 2 * Math.PI;
        goal = [ob.x + Math.cos(rad33) * (ob.radius + FP * 10), ob.y + Math.sin(rad33) * (ob.radius + FP * 10)];
        arriveR = FP * 2;
      }
      // v26 relief via-centre support (83ba g1: the v26c flip came from the
      // relief scout's transit fire at centre — Embt#5 hp59 vs 85 and MBT#1
      // hp160 vs 135 at t1000 flipped the 2v2 trade). Make it deliberate:
      // while enemy armour holds centre and the flank leak is under 500t,
      // the relief scout contests centre first (MG dps + denial), then
      // proceeds to the flank once centre armour clears.
      // v33 close-kill vs a soft holder: the 0.92r edge-hug parks the
      // contesting scout 7-9t from the holder with nav steer holding the
      // hull on the orbit tangent, so the MG (fires only within ~8° of
      // hull alignment) never shoots — 0e87 holders sat at hp15/hp48
      // through 430/197 contest ticks, untouched. Vs a scout/drone/
      // engineer holder the contesting scout drives at the holder
      // (goal clamped inside the radius so the contest never lapses)
      // and weapons steer aligns the hull (steer protection lifted
      // below while the holder is in gun range). Armour holders keep
      // the edge-hug + break-off behaviour exactly.
      const softHolder33 = o.contacts.find(c => (c.kind === "scout" || c.kind === "drone" || c.kind === "engineer") && dist(c.x, c.y, ob.x, ob.y) <= ob.radius + FP * 2) || null;
      if (pairWait33) { /* goal set by the pair sync-wait above */ }
      else if (softHolder33 && hpFrac >= 0.35) {
        const hx = softHolder33.x - ob.x, hy = softHolder33.y - ob.y;
        const hd = Math.max(1, Math.hypot(hx, hy));
        const rr33 = Math.min(hd, ob.radius * 0.95);
        goal = [ob.x + hx / hd * rr33, ob.y + hy / hd * rr33];
        arriveR = FP * 3;
        st(u).closeKill33 = tickNow;
      }
      else if (myFlankTask.viaCentre && centre && ctx.enemyArmourInCentre >= 1 && tickNow - myFlankTask.since < 350) { goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4; }
      else if (dObT <= ob.radius / FP) { goal = occupierGoal(u, ob, true, 0, 0.92); arriveR = FP * 0.4; }
      else {
        // v21: drive at the objective CENTRE (the v13 comment said this; the code
        // drove at a static 0.92r edge point on the approach bearing). The edge
        // point sits in the tight pocket west of mochi F2 (ruin cluster + water
        // corner): the tasked scout wedged 17.5t out for 610t and never entered
        // (m_37433ef88c59 g1, F2 leaked 4112 pts = the whole enemy score; g2 F1
        // 9202 pts; waypoint m_97b842c75608 g1 minDistTasked 31.5). A centre goal
        // lets A* choose any entry bearing; the edge-hug sweep above takes over
        // the tick the radius is entered.
        goal = [ob.x, ob.y]; arriveR = FP * 1.0;
      }
    }
  }
  // v44 scout sweep: strong missile signature with no missile memory —
  // the scout (sensor 30, 6t/s, tight turning radius) is the best
  // searcher; sweep the enemy-side ring to seed contact while MBTs
  // stage/hold. Armour contact <=16t breaks off to a centre-side
  // standoff (scout dies to 2 MBT hits).
  if (false && centreOpen && tickNow - strongSig44Tick < 700 && huntDraftOk42 && hpFrac > 0.3 && centre && !ctx.missileMem && friends.filter(f => f.kind === "scout").sort((x, y) => x.id - y.id)[0]?.id === u.id && !(duty && duty.centre === u.id && !friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 2))) {
    const sS = st(u);
    if (sS.sweepBf44 !== strongSig44Tick) { sS.sweepBf44 = strongSig44Tick; sS.sweepGoal44 = null; wedgeClear(); sS.navEscalate = 1; sS.path = null; sS.lastRepath = -999; if (!repathQueue.includes(u.id)) repathQueue.push(u.id); }
    const armourNearS = o.contacts.filter(c => c.kind === "mbt" || c.kind === "apc").sort((x, y) => distT(u.x, u.y, x.x, x.y) - distT(u.x, u.y, y.x, y.y))[0];
    if (armourNearS && distT(u.x, u.y, armourNearS.x, armourNearS.y) <= 16) {
      const aS = angleTo(armourNearS.x, armourNearS.y, centre.x, centre.y);
      const rS = (aS / FULL) * 2 * Math.PI;
      goal = [armourNearS.x + Math.cos(rS) * FP * 24, armourNearS.y + Math.sin(rS) * FP * 24];
      arriveR = FP * 3; fleeing = true;
    } else {
      if (!sS.sweepGoal44 || tickNow >= (sS.sweepUntil44 || 0) || dist(u.x, u.y, sS.sweepGoal44[0], sS.sweepGoal44[1]) < FP * 5) {
        const axS = angleTo(centre.x, centre.y, enemySpawnPt[0], enemySpawnPt[1]);
        const sideS = Math.sin(((angleTo(centre.x, centre.y, u.x, u.y) - axS) / FULL) * 2 * Math.PI) >= 0 ? 1 : -1;
        const angS = (axS + sideS * Math.round(FULL * 0.06)) & (FULL - 1);
        const radS = (angS / FULL) * 2 * Math.PI;
        sS.sweepGoal44 = [centre.x + Math.cos(radS) * FP * 30, centre.y + Math.sin(radS) * FP * 30];
        sS.sweepUntil44 = tickNow + 220;
      }
      goal = sS.sweepGoal44; arriveR = FP * 4;
    }
  }
  if (!goal && centreOpen && droneThreat && (missileThreat || (blindFire && tickNow - blindFire.tick < 700 && centre && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(c.x, c.y, centre.x, centre.y) <= 22)))) {
    // v21 post-open drone hunt: the drone (eye 40) spots centre units over hills
    // ground sensors cannot clear, so missile locks complete from dC16-24 park
    // spots while our MBTs stay blind (a861 g2: missiles hp90 untouched, both
    // MBTs ground down; mochi g1: 5 missile fires, eliminated while ahead).
    // Killing the drone forces the missile to self-spot at 18t through ground
    // LOS. Hunt only with the centre staffed by another unit (or not leaking),
    // never as the sole centre occupier.
    // v27: blind fire also arms this hunt — the v21 gate required a missile
    // memory, which is exactly what blind fire lacks (c578 g1: scout sat in
    // centre while two drones spotted 120hp volleys for 900t). Chasing the
    // drone pushes it toward the missile park and seeds missile memory via
    // the scout's 30t sensor.
    const droneC = o.contacts.find(c => c.kind === "drone" && distT(u.x, u.y, c.x, c.y) <= 34);
    const otherInside = centre && friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius);
    const iAmCentre = duty && duty.centre === u.id;
    // v42 scope (house hunter 3041712678): v42's window-drop blind
    // detection arms this hunt in pictures v41 never hunted in —
    // with a live enemy MBT covering the drone (~10t away), the
    // hunting scout died en route and the endgame collapsed. Same
    // armour-cover scope as droneHunt42.
    const droneCovered42 = droneC && ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && distT(droneC.x, droneC.y, m.x, m.y) <= 30);
    if (droneC && !droneCovered42 && huntDraftOk42 && hpFrac > 0.3 && (otherInside || (!iAmCentre && !ctx.centreLeak))) {
      goal = predictPos(droneC, 18); arriveR = FP * 6;
    } else if (!droneC && blindFire && huntDraftOk42 && tickNow - blindFire.tick < 700 && !ctx.missileMem && otherInside && hpFrac > 0.3) {
      // no drone in reach: sweep the victim->drone-memory ray sector
      let droneM = null, bdS = 1e9;
      for (const m of ctx.memList) {
        if (m.kind !== "drone" || tickNow - m.last >= 300) continue;
        const d = distT(blindFire.x, blindFire.y, m.x, m.y);
        if (d < bdS) { bdS = d; droneM = m; }
      }
      if (droneM && bdS > 1) {
        const ux = (droneM.x - blindFire.x) / (bdS * FP), uy = (droneM.y - blindFire.y) / (bdS * FP);
        goal = [clamp(blindFire.x + ux * FP * 26, FP * 4, FP * (W - 5)), clamp(blindFire.y + uy * FP * 26, FP * 4, FP * (H - 5))];
        arriveR = FP * 5;
      } else if (centre) {
        // v44: no drone to ray-cast (77bb: missile+2MBT draft) — sweep
        // the enemy-side ring point to seed missile contact with the
        // scout's 30t sensor while the MBTs hold centre
        const base44 = angleTo(centre.x, centre.y, enemySpawnPt[0], enemySpawnPt[1]);
        const a44 = base44 + Math.round(Math.sin(tickNow / 170) * 0.6 * FULL / (2 * Math.PI));
        const rad44 = (a44 / FULL) * 2 * Math.PI;
        goal = [centre.x + Math.cos(rad44) * FP * 30, centre.y + Math.sin(rad44) * FP * 30];
        arriveR = FP * 5;
      }
    }
  }
  // v49 finish-assist: a free scout finishes a nearly-dead armour hull a
  // friendly MBT is trading (dcd5 g1: scout parked dC40 while MBT#2 solo-
  // ground MBT#6 hp10->7 and died; scout rear hits deal 4/hit vs MBT rear
  // armour 4). Rear-arc goal; weapons badMatch gate handles facing.
  if (false && !goal && !myFlankTask && !ffScout48 && hpFrac >= 0.35) {
    const fin49 = o.contacts.filter(c => (c.kind === "mbt" || c.kind === "apc") && (c.hpFrac / FP) * ((R.units[c.kind] && R.units[c.kind].hp) || 100) <= 12 && distT(u.x, u.y, c.x, c.y) <= 34 && friends.some(f => f.kind === "mbt" && distT(f.x, f.y, c.x, c.y) <= 20)).sort((a, b) => distT(u.x, u.y, a.x, a.y) - distT(u.x, u.y, b.x, b.y))[0];
    const soleC49 = centre && dist(u.x, u.y, centre.x, centre.y) <= centre.radius && !friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius);
    if (fin49 && !soleC49) {
      const hd49 = (fin49.heading / FULL) * 2 * Math.PI;
      goal = [fin49.x - Math.cos(hd49) * FP * 8, fin49.y - Math.sin(hd49) * FP * 8];
      arriveR = FP * 2;
    }
  }
  if (!goal && ctx.lastStand && friends.length === 1 && centre) {
    // v11 last-stand: deny the centre bleed or score an empty flank — parking
    // at dC~28 loses 4/tick for nothing (5bc g1). Sole scout vs a single holder
    // edge-hugs the centre (denial 4/tick beats flank 2/tick) and flees to the
    // empty flank only when armour closes point-blank; vs 2+ holders the
    // contest dies in <100t, so flank-scoring + rotation wins. With an MBT
    // alive contesting, the scout flank-scores unless the MBT is about to die.
    const sLs = st(u);
    const ef = (ctx.emptyFlanks || []).map(i => objectives[i]).sort((a, b) => distT(u.x, u.y, a.x, a.y) - distT(u.x, u.y, b.x, b.y))[0] || null;
    let dArm = 999;
    for (const m of ctx.memList) {
      if (tickNow - m.last > 200 || (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile")) continue;
      dArm = Math.min(dArm, distT(u.x, u.y, m.x, m.y));
    }
    const holderWeak = ctx.centreHolderN === 0 || ctx.centreHolderHp < 0.5;
    const mbtAlive = friends.some(f => f.kind === "mbt" || f.kind === "apc");
    const mbtHurt = mbtAlive && ctx.mbtPrimary && ctx.mbtPrimary.hp / ctx.mbtPrimary.maxHp < 0.35;
    const leadLs = o.score[SIDE] - o.score[1 - SIDE];
    const remainingLs = Math.max(0, R.maxTicks - tickNow);
    if (ctx.centreLeak) {
      if (holderWeak) { sLs.lsMode = "contest"; goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4; }
      else if (ef && (ctx.centreHolderN >= 2 || leadLs > 2 * remainingLs + 200)) {
        // flank-score mode; armour closing on the scout rotates it back to denial
        if (dArm < 16) { sLs.lsMode = "contest"; goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4; }
        else { sLs.lsMode = "flank"; goal = occupierGoal(u, ef, false); arriveR = FP * 0.4; }
      } else {
        // contest with flee-on-close hysteresis
        if (sLs.lsMode === "flank" && ef && dArm <= 14 && hpFrac >= 0.4) { goal = occupierGoal(u, ef, false); arriveR = FP * 0.4; }
        else if (dArm < 7 || hpFrac < 0.4) {
          if (ef) { sLs.lsMode = "flank"; goal = occupierGoal(u, ef, false); arriveR = FP * 0.4; }
          else { sLs.lsMode = "contest"; goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4; }
        } else { sLs.lsMode = "contest"; goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4; }
      }
    } else if (!ctx.usInCentre && (duty === "centre" || !mbtAlive)) {
      // centre empty/contested with nobody scoring: occupy it (4/tick > flank 2)
      sLs.lsMode = "contest"; goal = occupierGoal(u, centre, ctx.enemyArmourNearCentre > 0, 0, 0.85); arriveR = FP * 0.4;
    } else if (ef && !mbtHurt && ctx.usInCentre) {
      sLs.lsMode = "flank"; goal = occupierGoal(u, ef, false); arriveR = FP * 0.4;
    } else if (ef && mbtAlive && !ctx.usInCentre && duty !== "centre") {
      sLs.lsMode = "flank"; goal = occupierGoal(u, ef, false); arriveR = FP * 0.4;
    } else {
      sLs.lsMode = "contest"; goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4;
    }
    if (goal && dArm < 9 && sLs.lsMode === "contest") fleeing = true; // weapons must not turn a fleeing scout back
  }
  if (!goal && duty === "centre" && centre) {
    // OCCUPATION: live inside the centre radius from just before it opens. Never abandon a
    // held centre for a flank (g2 holder left at t~800 and died); leave only with relief
    // inside and hp critical. Dying while contesting beats leaving (stops 4 pts/tick).
    const reliefInside = friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius);
    const armourFree36 = !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400);
    if (tickNow < centreOpens - 30) {
      // flanks score from tick 0: raid the far flank early, return in time for centre-open.
      // v7: raid aborts the moment enemy armour approaches centre (duty relief must be
      // fast — cd05's flank scout inherited centre duty at t234 but arrived t591)
      const farState = farFlank ? stObj(farFlankIdx) : null;
      const enemyArmourAtCentre = armorCountNear(centre, FP * 10) > 0;
      // v49: raid aborts the moment armour memory closes on the scout — the
      // eb5a raid drove into the advancing MBT pair and died @213.
      const raidArmourNear49 = ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 200 && distT(u.x, u.y, m.x, m.y) <= 28);
      const raidOk = farFlank && tickNow < 260 && !enemyArmourAtCentre && !raidArmourNear49 && !(farState && farState.owner === SIDE) && armorCountNear(farFlank, FP * 8) === 0 && hpFrac > 0.6;
      if (raidOk) { goal = occupierGoal(u, farFlank, false); arriveR = FP * 0.4; }
      else {
        // v7 scout preservation: stage WITH the MBTs, not alone at the centre stage
        // point (cd05: centre scout died t234 pre-open to scout+drone+MBT/missile
        // support fire; we lost anti-air and vision for the whole game)
        // v49: ABLATION A removed — staging at stagePt with no MBT near put
        // the centre scout inside enemy gun range alone (eb5a: died @213).
        const mbtNearStage = friends.some(f => (f.kind === "mbt" || f.kind === "apc") && dist(f.x, f.y, centre.stagePt[0], centre.stagePt[1]) <= FP * 20);
        const armourNearStage = ctx.memList.some(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.stagePt[0], centre.stagePt[1]) <= FP * 22);
        // shadow the MBTs only until open-150; after that the scout must be at centre
        // to contest at open even if the MBTs are still detouring (1518505955: scout
        // shadowed a stuck MBT to dC40 and centre bled uncontested for 500 ticks)
        // drone-spotted missile one-shots a scout staged in the open (2323661502:
        // scout died t234 at stagePt, lock from drone at 20t, missile at 33t) —
        // under missile+drone threat, shadow the MBTs in cover until open-100
        // v36: re-enabled narrowly for armour-free missile drafts
        // (b43a 2xmissile+2xdrone: centre scout staged in the open at
        // stagePt ate a drone-spotted lock and died t345/t401 pre-open;
        // with no enemy armour in memory the MBTs are the missile
        // hunters and the scout's job is to stay alive in cover until
        // open-100, not to hold the stage point).
        const missileCover = missileThreat && droneThreat && armourFree36;
        if ((mbtNearStage || !armourNearStage || !mbt || tickNow >= centreOpens - 150) && !missileCover) { goal = centre.stagePt; arriveR = FP * 1.5; }
        else {
          const a = angleTo(mbt.x, mbt.y, centre.x, centre.y);
          const rad = (a / FULL) * 2 * Math.PI;
          goal = [mbt.x + Math.cos(rad) * FP * 6, mbt.y + Math.sin(rad) * FP * 6];
          // under drone+missile threat, shadow from cover: forest breaks the lock LOS
          if (missileThreat && droneThreat) {
            let best = null, bd = FP * 6;
            for (const [tx, ty] of coverTiles) {
              const c = tileCentre(tx, ty);
              const d = dist(c[0], c[1], goal[0], goal[1]);
              if (d < bd) { bd = d; best = c; }
            }
            if (best) goal = best;
          }
          arriveR = FP * 1.5;
        }
      }
      // reactive preservation: stage aggressively, but fall back to the MBTs when
      // armour + drone close on the scout while support is far (cd05: scout died t234
      // trading vs scout+drone+MBT/missile support; house hunter punishes preemptive
      // shadowing by keeping its drone alive — retreat only on real convergence)
      const armourNearScout2 = ctx.memList.some(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && distT(u.x, u.y, m.x, m.y) <= 18);
      // v36: a missile does not need to be within 18t to kill the
      // staged scout — drone eye (40) + missile range (40) locks from
      // 23-36t (b43a deaths). Missile memory within 40t + drone
      // threat + MBT support far = same fall-back to the MBT shadow.
      const missileNearScout36 = ctx.memList.some(m => m.kind === "missile" && tickNow - m.last < 240 && distT(u.x, u.y, m.x, m.y) <= 40);
      if ((armourNearScout2 || missileNearScout36) && droneThreat && mbt && distT(u.x, u.y, mbt.x, mbt.y) > 16) {
        const a = angleTo(mbt.x, mbt.y, centre.x, centre.y);
        const rad = (a / FULL) * 2 * Math.PI;
        goal = [mbt.x + Math.cos(rad) * FP * 6, mbt.y + Math.sin(rad) * FP * 6];
        arriveR = FP * 1.5;
      }
      // v28: the preservation above requires a drone, but mirror drafts
      // kill the staged centre scout with plain armour mass (fb68: scout
      // #4 t314 + #3 t510 vs an enemy MBT pair inside the radius; ad11
      // g1 t284/t436; 9f6b g2 t471/t576 — every recent loss starts with
      // both scouts dead by ~t576, after which flank contest and drone
      // warning die with them). Two or more enemy armour within 22t of
      // the scout pre-open is convergence enough: shadow the MBTs until
      // open-60, then return to contest the open.
      // v29: e975 (3-MBT centre rush) killed the centre scout at t208 —
      // the v28 trigger (2+ armour within 22t of the SCOUT) fires only
      // once the mass is already on top of it, and by then the scout is
      // 15t+ ahead of its MBTs with no escape lane. Pace the scout
      // against convergence on the CENTRE instead: 2+ armour within 30t
      // of centre while the nearest friendly MBT is >12t away means the
      // scout is outrunning its support into a mass — shadow until
      // open-45, then contest the open with the pair.
      const armourMassNearScout = ctx.memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && distT(u.x, u.y, m.x, m.y) <= 22).length;
      const armourMassAtCentre = centre ? ctx.memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.x, centre.y) <= FP * 30).length : 0;
      // centre-convergence arm only while our MBTs are genuinely behind
      // (nearest MBT dC>14): with the pair already in band (brawler seed
      // 535203442 s1, MBTs dC8 at t400) pacing the scout back only
      // desyncs the open contest and flips a WIN.
      const mbtBehind29 = mbt && centre && distT(mbt.x, mbt.y, centre.x, centre.y) > 14;
      const paceNear29 = armourMassNearScout >= 2 && tickNow < centreOpens - 60 && mbt && distT(u.x, u.y, mbt.x, mbt.y) > 10;
      // v30: f199 — the 2-armour trigger fires only at t230 (first
      // sightings t210-230 under sensor limits), by which time the
      // scout is dC9 at full speed into the centre and dies t290
      // despite the shadow goal (stale centre-bound path + turn
      // radius). A drone at centre + the FIRST armour sighting
      // converging is convergence enough: the dive is allowed while
      // no armour is seen (hunter seed 387276917: the dive cripples
      // the drone hp30->14 and seeds missile memory — pacing on
      // drone alone flipped it to a loss), but the tick armour
      // appears the scout breaks off with a forced repath. MBTs
      // staged in band (dC<=14) disable the arm.
      // fresh<60: memory of a dead drone keeps hpFrac>0 for ~200t
      // (hunter 3668339987: drone died t203, pacing fired t340 on
      // the stale entry and pulled the scout out of the contest).
      const droneAtCentre30 = ctx.droneCentre30;
      // drone clause only while support is genuinely far (EVERY MBT
      // dC>22): hunter 3668339987 flipped when pacing on a dead
      // drone's memory pulled the scout out of the open contest
      // while our MBTs were already in band (dC16-22); hunter
      // 147926525 flipped when mbts[0] was dC22.6 but the other MBT
      // was already staged at dC8.8.
      const mbtFar30 = ctx.mbtFar30;
      // v34 (203f): the distT>12 exemption left the scout unpaced 8t ahead of
      // a band-stalled MBT while 3 enemy MBTs converged — proximity to an MBT
      // that is itself outside the band is not cover; the scout is still the
      // forward target and dies first (g1 t319, g2 t239). Pace when the scout
      // is ahead of its MBT toward centre and the MBT has not reached the band.
      const scoutAhead34 = mbt && centre && distT(u.x, u.y, centre.x, centre.y) < distT(mbt.x, mbt.y, centre.x, centre.y) - 3;
      const paceCentre29 = ((armourMassAtCentre >= 2 && mbtBehind29 && !droneThreat) || (armourMassAtCentre >= 1 && droneAtCentre30 && mbtFar30)) && tickNow < centreOpens - 45 && mbt && (distT(u.x, u.y, mbt.x, mbt.y) > 12 || (mbtBehind29 && scoutAhead34));
      // v30: f199 — the centre-convergence arm was cancelled by any
      // drone threat, but drone+MBT+missile converging on centre with
      // our MBTs dC35+ is exactly when pacing matters: the scout
      // staged at centre, traded the drone, then died t290 to the
      // MBT+missile pair. The drone exemption stays only on the
      // scout-proximity arm (reactive preservation above already
      // shadows on armour+drone convergence near the scout).
      // v33: paceNear29's 22t trigger fires too late vs a 3-MBT rush —
      // 6e67's centre scout died t245/t279 at d19 from three MBTs; at
      // scout+MBT closing speed the 22t trigger leaves ~45t to turn and
      // repath. Three or more armour within 26t of the scout pre-open
      // is a mass, not a trade: shadow the MBTs until open-45.
      // MBT/missile mass only: an APC-inclusive count also paced the
      // 9adc centre scout (MBT+2APC draft), whose early MG trade vs the
      // enemy scout seeds the pair-contest timing — pacing it flipped
      // 9adc g1 WIN->LOSS. APC guns (24dmg) do not one-volley a scout.
      const armourMass26 = ctx.memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "missile") && distT(u.x, u.y, m.x, m.y) <= 26).length;
      // v34 (203f): MBT range is 30 — a scout within 30t of 3 MBTs is already
      // in volley range; the 26t window plus the distT>10 exemption meant
      // pacing never fired live (mass26 read 2 at the death approach, scout
      // 8t from its MBT). Count the mass at 30t and drop the proximity
      // exemption while the scout is ahead of its MBT.
      const armourMass30 = ctx.memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "missile") && distT(u.x, u.y, m.x, m.y) <= 30).length;
      const paceMass33 = armourMass30 >= 3 && tickNow < centreOpens - 45 && mbt && (distT(u.x, u.y, mbt.x, mbt.y) > 10 || scoutAhead34);
      // v36: missile-only convergence (b43a: 2 missiles + 2 drones,
      // no armour — every mass trigger above needs 2-3 armour or
      // MBTs far behind, so the centre scout staged in the open and
      // ate drone-spotted locks t345-465). Missile memory within
      // 40t of the scout + drone threat + armour-free draft = pace
      // to the MBT shadow until open-45 like the mass triggers.
      const paceMissile36 = armourFree36 && droneThreat && tickNow < centreOpens - 45 && mbt && ctx.memList.some(m => m.kind === "missile" && tickNow - m.last < 240 && distT(u.x, u.y, m.x, m.y) <= 40);
      if ((paceNear29 && !droneThreat) || paceCentre29 || paceMass33 || paceMissile36) {
        // v30: force an immediate repath toward the shadow goal —
        // following the stale centre-bound path at point-blank range
        // is what killed the f199 scout after pacing fired t230.
        // fleeing (weapons must not turn the scout back) is scoped to
        // drone/missile threat: in mirror MBT trades the shadowing
        // scout's MG fire is part of the winning trade (starter
        // 1936384585 s1 flipped when fleeing suppressed it).
        if (droneThreat || missileThreat) fleeing = true;
        const sP = st(u);
        if (!sP.paceEscAt || tickNow - sP.paceEscAt > 120) { sP.paceEscAt = tickNow; sP.navEscalate = 1; sP.path = null; sP.lastRepath = -999; sP.stepGoal = null; sP.viaGoal = null; if (!repathQueue.includes(u.id)) repathQueue.push(u.id); }
        const a = angleTo(mbt.x, mbt.y, centre.x, centre.y);
        const rad = (a / FULL) * 2 * Math.PI;
        // v34: vs a 3+ armour mass the forward shadow (MBT+6) still leaves the
        // scout the closest target inside volley range — shadow BEHIND the
        // MBT (-4) so the MBT hull takes the trade and the scout contests
        // only once the pair drives in.
        const shadowOff34 = paceMass33 ? -4 : 6;
        goal = [mbt.x + Math.cos(rad) * FP * shadowOff34, mbt.y + Math.sin(rad) * FP * shadowOff34];
        arriveR = FP * 1.5;
      }
      // v30: f199 — the drone dive below overrode pacing entirely:
      // armour was 31t from the scout at t200 (engage looked safe) but
      // converging on the CENTRE, the scout's destination; it killed
      // the drone t231 then died t290 point-blank vs MBT+missile with
      // our MBTs still dC35+. When the centre-convergence pace arm is
      // active, the scout shadows its MBTs and the drone kill waits
      // for armour cover.
      if (tgt && tgt.kind === "drone" && !paceCentre29) {
        // kill the drone early: it is the missile's eyes (2323661502/1401181143: drone
        // lived, missile one-shot scouts and ground MBTs down). Engage within 20t when
        // no enemy armour is within 16t of the scout — drone kill (~50t) beats the
        // missile lock (50t) + flight when started at first contact.
        const armourNearScout = ctx.memList.some(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && distT(u.x, u.y, m.x, m.y) <= 16);
        if (!armourNearScout && distT(u.x, u.y, tgt.x, tgt.y) <= 20) { goal = predictPos(tgt, 22); arriveR = FP * 8; }
        else if (mbt) {
          const a = angleTo(tgt.x, tgt.y, mbt.x, mbt.y);
          const rad = (a / FULL) * 2 * Math.PI;
          goal = [tgt.x + Math.cos(rad) * FP * 16, tgt.y + Math.sin(rad) * FP * 16];
          arriveR = FP * 2;
        }
      }
    } else if (hpFrac < 0.22 && reliefInside && mbt) {
      goal = [mbt.x, mbt.y]; arriveR = FP * 6;
    } else if (ctx.centreState && ctx.centreState.owner === SIDE && ctx.centreState.state === "held" && ctx.enemyArmourInCentre === 0 && ctx.enemyArmourNearCentre === 0 && ctx.wideEnemyArmourNearCentre === 0 && ctx.mbtPrimary && ctx.mbtPrimary.hp / ctx.mbtPrimary.maxHp > 0.6 && friends.some(f => f.kind === "mbt" && dist(f.x, f.y, centre.x, centre.y) <= centre.radius) && farFlank && !(stObj(farFlankIdx) && stObj(farFlankIdx).owner === SIDE) && armorCountNear(farFlank, FP * 8) <= 1 && !defensive) {
      // v7: wide window + healthy holder required — the +8t window read an enemy
      // MBT+missile at dC10-19 as "unthreatened" and the centre scout raided 48t away
      // while its MBT died (2084311110/3041712678: contest delayed ~250t, scout died)
      // centre held by our MBT inside and unthreatened: the scout is free to score the far
      // flank (v3 won the scoring race this way); it returns the tick centre is threatened
      // because enemyArmourNearCentre>0 breaks this branch.
      goal = occupierGoal(u, farFlank, armorCountNear(farFlank, FP * 6) > 0);
      arriveR = FP * 1.0;
    } else {
      const threatened = ctx.enemyArmourInCentre > 0 || (ctx.enemyArmourNearCentre > 0 && !ctx.mbtSupportNearCentre);
      // v7 last-unit contest vs lone missile survivor (d6e g2: replacement scout never
      // re-contested, missile+drone killed it at leisure, eliminated while ahead
      // 2164-344): a missile cannot fire inside its 6t minimum range — orbit it at 4t
      // inside the radius and MG it down (side armour 4 net/shot); it must retreat to
      // regain range, surrendering the centre. Approach through cover while the drone
      // spots, so the 50t lock never completes on the way in.
      const noArmour = !friends.some(f => f.kind === "mbt" || f.kind === "apc");
      const mis = ctx.missileMem && tickNow - ctx.missileMem.last < 300 ? ctx.missileMem : null;
      // min-range orbit only vs a LONE missile: orbiting at 4t under a live enemy MBT
      // is suicide — vs MBT+missile, edge-hug contest at 0.92r instead
      const eMbtNear = ctx.memList.some(m => tickNow - m.last < 300 && (m.kind === "mbt" || m.kind === "apc") && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 20);
      if (noArmour && mis && !eMbtNear && dist(mis.x, mis.y, centre.x, centre.y) <= centre.radius + FP * 20) {
        const dMis = distT(u.x, u.y, mis.x, mis.y);
        if (dMis <= 14) {
          const a = angleTo(mis.x, mis.y, u.x, u.y) + Math.round(Math.sin(tickNow / 30) * 0.8 * FULL / (2 * Math.PI));
          const rad = (a / FULL) * 2 * Math.PI;
          goal = [mis.x + Math.cos(rad) * FP * 4, mis.y + Math.sin(rad) * FP * 4];
          arriveR = FP * 1.5;
        } else if (droneThreat) {
          let best = null, bd = FP * 12;
          for (const [tx, ty] of coverTiles) {
            const c = tileCentre(tx, ty);
            if (dist(c[0], c[1], centre.x, centre.y) > centre.radius + FP * 10) continue;
            const d = dist(c[0], c[1], u.x, u.y);
            if (d < bd) { bd = d; best = c; }
          }
          goal = best || occupierGoal(u, centre, true);
          arriveR = FP * 1.2;
        } else {
          goal = occupierGoal(u, centre, true);
          arriveR = FP * 1.0;
        }
      } else {
        // v7: vs 2+ armour in radius with no MBT support yet, hug the own-side edge at
        // 0.92r — still contesting, maximally far from the holder while MBTs sync.
        // Last scout vs MBT+missile also edge-hugs: contesting at the edge stops the
        // score bleed without point-blank exposure to both guns.
        // v8: a lone scout vs ANY armour in the radius edge-hugs (922480359: scout
        // contested at 0.85r point-blank vs a lone MBT and died, then the last scout
        // died approaching — eliminated while ahead 6604-684)
        // v23: edge-hug vs 2+ armour in centre even with MBT support present —
        // 1bad g2 scout#7 sat at the centre point and died to 3-MBT focus in 2
        // ticks (t1166) while our MBT traded beside it; 0.92r own-side keeps
        // the contest and shifts focus onto the 160hp hulls.
        const massCentre = ctx.enemyArmourInCentre >= 3;
        // v30: f199 — an MBT inside the radius + a missile parked just
        // outside it read as "1 armour in centre", so the unsupported
        // scout contested point-blank (dC1.8-2.6) and died t290 to the
        // pair. Count the near-centre armour band (radius+8): vs 2+
        // band armour with no MBT support near centre, standoff at
        // r+8 like the 3-MBT mass case; with support, edge-hug.
        const pairStandoff30 = ctx.enemyArmourNearCentre >= 2 && !ctx.mbtSupportNearCentre;
        // v48 scout escort: vs a 3+ armour mass the support band (dC<=22)
        // reads "supported" while the nearest MBT is still 18t out and
        // not trading — the centre scout edge-hugged inside the radius
        // and died to 2-3 guns (3434 g1 scout#7 @486, MBTs dC18/38).
        // Stand off r+18 until a friendly MBT is actually in the trade
        // zone (dC<=12). Scoped to 3+ armour memory: mirror 2MBT trades
        // keep the v30 edge-hug (starter 56502658 ablation).
        const armourMem48 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 1200).length;
        const nearestMbtDC48 = friends.filter(f => f.kind === "mbt").reduce((mn, f) => Math.min(mn, distT(f.x, f.y, centre.x, centre.y)), 999);
        const escort48 = armourMem48 >= 3 && ctx.enemyArmourNearCentre >= 2 && nearestMbtDC48 > 12;
        // v30 ablation: edge-hugging WITH MBT support present flipped
        // starter seed 56502658 (scout MG/denial at the centre point
        // is part of the winning trade; edge-hug lets both enemy
        // MBTs focus our entrant). Keep v29 edgeHug formula; the
        // band count only drives the unsupported standoff.
        // v33: a fresh missile memory in the centre band edge-hugs the
        // centre scout even with MBT support present — 0e87's centre
        // scout contested at the centre point and died to missile locks
        // at t486/t688 (missile d19-20, drone spotting) while our MBTs
        // traded beside it. Scoped to missile threat only; the v30
        // ablation (edge-hug vs MBT pairs flips starter trades) is
        // untouched, and the drone-hunt branch above still runs.
        // v33 refinement: edge-hug vs a missile only when no drone
        // spots near the centre — with a spotter up, the scout must
        // pressure the centre/drone instead; edge-hugging gave the
        // missile free locks on our MBTs (hunter 147926525 s1 flipped
        // W->L: MBT#5 hp59 at t800 vs v32 hp100).
        const droneSpot33 = ctx.memList.some((m) => m.kind === "drone" && tickNow - m.last <= 120 && distT(m.x, m.y, centre.x, centre.y) <= 30);
        const missileBand33 = missileThreat && ctx.missileMem && dist(ctx.missileMem.x, ctx.missileMem.y, centre.x, centre.y) <= centre.radius + FP * 20 && !droneSpot33;
        const edgeHug = massCentre || (ctx.enemyArmourInCentre >= 2 && !ctx.mbtSupportNearCentre) || (noArmour && ctx.enemyArmourInCentre >= 1) || missileBand33;
        if ((massCentre && !ctx.mbtSupportNearCentre) || pairStandoff30 || escort48) {
          // v23 F5: approaching a 3-MBT centre mass unsupported is a 2-volley
          // death (ec0d scout#7 t591, 1bad scout#4 t1201). Hold a standoff at
          // r+8 on the own side until an MBT syncs; the conceded centre ticks
          // cost less than the scout + the 2v3 trade that follows its death.
          fleeing = true;
          const dx = u.x - centre.x, dy = u.y - centre.y;
          const dd = Math.max(1, Math.sqrt(dx * dx + dy * dy));
          // v45: r+8 sat inside the 3-MBT point-blank kill zone (3257 g2
          // scout 60->15 in one shell at dC8, dead t369, pair blinded).
          // Stand off r+18 and rotate the bearing off the nearest armour
          // memory's sight line when the straight point is exposed.
          const rr = centre.radius + FP * 18;
          let gx45 = centre.x + dx / dd * rr, gy45 = centre.y + dy / dd * rr;
          const nearArm45 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300).sort((a, b) => distT(a.x, a.y, centre.x, centre.y) - distT(b.x, b.y, centre.x, centre.y))[0];
          if (nearArm45 && losClear44(nearArm45.x, nearArm45.y, gx45, gy45, 30)) {
            const baseA45 = Math.atan2(dy, dx);
            for (const off45 of [0.6, -0.6, 1.1, -1.1]) {
              const cx45 = centre.x + Math.cos(baseA45 + off45) * rr, cy45 = centre.y + Math.sin(baseA45 + off45) * rr;
              const [tx45, ty45] = tileOf(cx45, cy45);
              if (passAt(tx45, ty45) && !losClear44(nearArm45.x, nearArm45.y, cx45, cy45, 30)) { gx45 = cx45; gy45 = cy45; break; }
            }
          }
          goal = [gx45, gy45];
          arriveR = FP * 1.5;
        } else {
          if (massCentre) fleeing = true;
          goal = occupierGoal(u, centre, threatened, 0, edgeHug ? 0.92 : undefined);
          arriveR = FP * 1.0;
        }
        // v48 screen-retreat (1d7c family): vs a live missile the scout
        // IS the anti-air asset — a centre scout caught by armour
        // contact with the MBT screen >10t behind falls back to the
        // screen instead of trading solo (g1 scout#4 died @819 21t
        // ahead of the MBT line; both scouts dead = missile invulnerable).
        if (ctx.missileMem && tickNow - ctx.missileMem.last < 900 && o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 16)) {
          let nearMbt48 = null, bd48 = 1e9;
          for (const f of friends) { if (f.kind !== "mbt") continue; const d48 = distT(u.x, u.y, f.x, f.y); if (d48 < bd48) { bd48 = d48; nearMbt48 = f; } }
          if (nearMbt48 && bd48 > 10) {
            fleeing = true;
            const a48 = Math.atan2(u.y - nearMbt48.y, u.x - nearMbt48.x);
            goal = [nearMbt48.x + Math.cos(a48) * FP * 6, nearMbt48.y + Math.sin(a48) * FP * 6];
            arriveR = FP * 1.5;
          }
        }
        // v49 armour-fire retreat: the screen-retreat above is missile-only.
        // A scout ground below 60% by armour fire with the MBT screen >10t
        // behind falls back to the screen (eb5a scout#3 hp15 @500, dead @529)
        // — unless it is the sole unit inside centre contesting the leak.
        if (hpFrac < 0.6 && o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 24)) {
          let nearMbt49 = null, bd49 = 1e9;
          for (const f of friends) { if (f.kind !== "mbt") continue; const d49 = distT(u.x, u.y, f.x, f.y); if (d49 < bd49) { bd49 = d49; nearMbt49 = f; } }
          const soleInside49 = centre && dist(u.x, u.y, centre.x, centre.y) <= centre.radius && !friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius);
          const contesting49 = objectives.some(ob49 => dist(u.x, u.y, ob49.x, ob49.y) <= ob49.radius);
          if (nearMbt49 && bd49 > 10 && !soleInside49 && !contesting49) {
            fleeing = true;
            const a49 = Math.atan2(u.y - nearMbt49.y, u.x - nearMbt49.x);
            goal = [nearMbt49.x + Math.cos(a49) * FP * 6, nearMbt49.y + Math.sin(a49) * FP * 6];
            arriveR = FP * 1.5;
          }
        }
        // v8 ahead-endgame kite: with no armour left and a lead that flank scoring
        // (2/tick) can defend against the centre bleed (4/tick), entering the radius
        // only risks elimination — score the flank and flee the MBT when it closes;
        // if it chases, the centre bleed stops anyway.
        const leadNow = o.score[SIDE] - o.score[1 - SIDE];
        const remaining = Math.max(0, R.maxTicks - tickNow);
        if (noArmour && eMbtNear && leadNow > 2 * remaining + 200 && nearFlank) {
          let mNear = null, bdM = 1e9;
          for (const m of ctx.memList) {
            if (tickNow - m.last > 200 || (m.kind !== "mbt" && m.kind !== "apc")) continue;
            const dd = distT(u.x, u.y, m.x, m.y);
            if (dd < bdM) { bdM = dd; mNear = m; }
          }
          if (mNear && bdM < 26) {
            fleeing = true;
            const a = angleTo(mNear.x, mNear.y, u.x, u.y);
            const rad = (a / FULL) * 2 * Math.PI;
            goal = [u.x + Math.cos(rad) * FP * 20, u.y + Math.sin(rad) * FP * 20];
            const [gtx, gty] = tileOf(goal[0], goal[1]);
            if (!passAt(gtx, gty)) {
              const rad2 = rad + 0.7;
              goal = [u.x + Math.cos(rad2) * FP * 20, u.y + Math.sin(rad2) * FP * 20];
            }
            arriveR = FP * 2;
          } else {
            goal = occupierGoal(u, nearFlank, false);
            arriveR = FP * 1.0;
          }
        }
      }
    }
  } else if (!goal && duty === "flank" && nearFlank) {
    // v6: with no friendly armour alive, a leaking centre outranks flank occupation —
    // a03's last scout orbited the flank for 2500 ticks while centre scored freely.
    // v7: an EMPTY centre counts too — d6e g2's centre sat empty from t1450 while the
    // last scout held the flank; not contesting is a guaranteed elimination/freeze loss.
    // Handover: centre contested/leaking/frozen with nobody inside — commit now even
    // while armour lives (f030 g1: backup scout stayed on the flank while the solo
    // MBT ground down 1v2 at the radius edge and the score froze at 924)
    if (centre && centreOpen && (ctx.handover || ((ctx.centreLeak || !ctx.usInCentre) && !friends.some(f => f.kind === "mbt" || f.kind === "apc")))) {
      goal = occupierGoal(u, centre, true); arriveR = FP * 0.4;
    } else {
    const s = stObj(nearFlankIdx);
    const weHoldFlank = s && s.owner === SIDE && s.state === "held";
    const armourHere = armorCountNear(nearFlank, FP * 6);
    if (weHoldFlank && ctx.flankQuiet && farFlank && !(stObj(farFlankIdx) && stObj(farFlankIdx).owner === SIDE) && armorCountNear(farFlank, FP * 8) <= 1 && !defensive && ctx.centreEmptyDur === 0) {
      // flank secure and quiet: take the far flank too (centre duty never rotates away;
      // v8: never rotate while the centre is bleeding uncontested)
      goal = occupierGoal(u, farFlank, armorCountNear(farFlank, FP * 6) > 0);
      arriveR = FP * 1.0;
    } else if (weHoldFlank && ctx.flankQuiet && centre && ctx.centreLeak && ctx.centreDutyInside === false) {
      // centre bleeding with nobody inside (duty unit en route/dead): go contest centre
      goal = occupierGoal(u, centre, true);
      arriveR = FP * 1.0;
    } else {
      // occupy/contest the near flank from tick 0 — orbiting inside beats parking at a
      // stage point (g2 survivor parked 1500+ ticks scoring nothing)
      const threatened = armourHere >= 1 && !(mbt && distT(mbt.x, mbt.y, nearFlank.x, nearFlank.y) <= 22);
      const boD = flankBreakOff(nearFlank);
      if (boD) {
        goal = standoffPt(nearFlank, boD); arriveR = FP * 2;
        if (boD.nearestD < 20) fleeing = true;
        const sB = st(u);
        if (!sB.boEscAt || tickNow - sB.boEscAt > 300) { sB.boEscAt = tickNow; sB.navEscalate = 1; sB.path = null; sB.lastRepath = -999; sB.stepGoal = null; sB.viaGoal = null; if (!repathQueue.includes(u.id)) repathQueue.push(u.id); }
      } else {
        goal = occupierGoal(u, nearFlank, threatened);
        arriveR = FP * 1.0;
      }
      if (hpFrac < 0.25 && armourHere >= 2 && mbt) { goal = [mbt.x, mbt.y]; arriveR = FP * 6; }
    }
    }
  } else if (!goal) {
    // support scout (extra): spotter + rear attacks, stays in mutual-support range
    const focusMbt = ctx.focus && ctx.focus.kind === "mbt" ? ctx.focus : null;
    if (tgt && tgt.kind === "drone") { goal = predictPos(tgt, 22); arriveR = FP * 8; }
    else if (centre && centreOpen && (ctx.handover || ctx.centreEmptyDur > 120 || (ctx.centreLeak && !ctx.centreDutyInside))) { goal = occupierGoal(u, centre, true); arriveR = FP * 0.4; }
    else if (focusMbt && mbt && distT(mbt.x, mbt.y, focusMbt.x, focusMbt.y) <= 30 && hpFrac > 0.45) {
      const rad = (focusMbt.heading / FULL) * 2 * Math.PI;
      goal = [focusMbt.x - Math.cos(rad) * FP * 11, focusMbt.y - Math.sin(rad) * FP * 11];
      arriveR = FP * 2;
    } else if (centre) {
      const spot = centre.spotTiles[0] || centre.edgePt;
      goal = (tickNow - lastCentreContact > 80 && enemyArmorNear(centre, FP * 8)) ? occupierGoal(u, centre, true) : spot;
      arriveR = FP * 1.5;
    }
    if (goal && missileThreat && droneThreat && mbt && !(tgt && tgt.kind === "drone")) {
      const dGoal = distT(mbt.x, mbt.y, goal[0], goal[1]);
      if (dGoal > 16) { const t = 15 / dGoal; goal = [mbt.x + (goal[0] - mbt.x) * t, mbt.y + (goal[1] - mbt.y) * t]; }
    }
  }
  // v44 sole-scout survival: with no friendly armour left, scout
  // death is elimination — score the far flank and keep 26t from
  // any armour memory instead of contesting centre vs an MBT
  // (starter 2084311110: scout died at centre with a 10000 lead)
  if (false && !friends.some(f => (f.kind === "mbt" || f.kind === "apc") && f.alive)) {
    const armMem44 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 600);
    if (armMem44.length) {
      let near44 = null, nd44 = 1e9;
      for (const m of armMem44) { const dd = distT(u.x, u.y, m.x, m.y); if (dd < nd44) { nd44 = dd; near44 = m; } }
      // a damaged sole scout also breaks off from an enemy scout
      if (hpFrac < 0.7) for (const m of ctx.memList) { if (m.kind !== "scout" || tickNow - m.last >= 300) continue; const dd = distT(u.x, u.y, m.x, m.y); if (dd < 20 && dd < nd44) { nd44 = dd; near44 = m; } }
      const scoutShadow44 = centre && dist(u.x, u.y, centre.x, centre.y) <= centre.radius + FP * 6 && (() => {
        const robust44 = (cx44, cy44) => !losClear44(near44.x, near44.y, cx44, cy44, 20) && !losClear44(near44.x + FP * 4, near44.y, cx44, cy44, 20) && !losClear44(near44.x - FP * 4, near44.y, cx44, cy44, 20) && !losClear44(near44.x, near44.y + FP * 4, cx44, cy44, 20) && !losClear44(near44.x, near44.y - FP * 4, cx44, cy44, 20);
        if (robust44(u.x, u.y) && dist(u.x, u.y, centre.x, centre.y) <= centre.radius) return [u.x, u.y];
        let best44 = null, bd44 = 1e9;
        for (let k44 = 0; k44 < 16; k44++) {
          const a44 = (k44 / 16) * 2 * Math.PI;
          for (const r44 of [0.45, 0.75]) {
            const cx44 = centre.x + Math.cos(a44) * centre.radius * r44, cy44 = centre.y + Math.sin(a44) * centre.radius * r44;
            const [ctx44, cty44] = tileOf(cx44, cy44);
            if (!passAt(ctx44, cty44) || !robust44(cx44, cy44)) continue;
            const dd44 = dist(u.x, u.y, cx44, cy44);
            if (dd44 < bd44) { bd44 = dd44; best44 = [cx44, cy44]; }
          }
        }
        return best44;
      })();
      if (scoutShadow44) { goal = scoutShadow44; arriveR = FP * 1.5; }
      else if (nd44 < 34) {
        // flee to forest cover the armour cannot see into
        let cov44 = null, covBd44 = 1e9;
        const [utx44, uty44] = tileOf(u.x, u.y);
        for (let dy44 = -18; dy44 <= 18; dy44 += 3) for (let dx44 = -18; dx44 <= 18; dx44 += 3) {
          const tx44 = utx44 + dx44, ty44 = uty44 + dy44;
          if (!inMap(tx44, ty44) || MAP.terrain[ty44 * W + tx44] !== 1 || !passAt(tx44, ty44)) continue;
          const cx44 = tx44 * FP + FP / 2, cy44 = ty44 * FP + FP / 2;
          if (losClear44(near44.x, near44.y, cx44, cy44, 20)) continue;
          const dd44 = dist(u.x, u.y, cx44, cy44);
          if (dd44 < covBd44) { covBd44 = dd44; cov44 = [cx44, cy44]; }
        }
        if (cov44) { goal = cov44; arriveR = FP * 1.5; }
        else {
          const fa44 = Math.atan2(u.y - near44.y, u.x - near44.x);
          goal = [u.x + Math.cos(fa44) * FP * 16, u.y + Math.sin(fa44) * FP * 16]; arriveR = FP * 2;
        }
      } else if (centre) {
        // hold a robust-shadow tile inside centre: the armour parks
        // at centre and cannot see the scout; score stays frozen
        let sh44 = null, shBd44 = 1e9;
        const robust44 = (cx44, cy44) => !losClear44(near44.x, near44.y, cx44, cy44, 20) && !losClear44(near44.x + FP * 4, near44.y, cx44, cy44, 20) && !losClear44(near44.x - FP * 4, near44.y, cx44, cy44, 20) && !losClear44(near44.x, near44.y + FP * 4, cx44, cy44, 20) && !losClear44(near44.x, near44.y - FP * 4, cx44, cy44, 20);
        if (robust44(u.x, u.y) && dist(u.x, u.y, centre.x, centre.y) <= centre.radius) { sh44 = [u.x, u.y]; shBd44 = 0; }
        for (let k44 = 0; k44 < 16; k44++) {
          const a44 = (k44 / 16) * 2 * Math.PI;
          for (const r44 of [0.45, 0.75]) {
            const cx44 = centre.x + Math.cos(a44) * centre.radius * r44, cy44 = centre.y + Math.sin(a44) * centre.radius * r44;
            const [ctx44, cty44] = tileOf(cx44, cy44);
            if (!passAt(ctx44, cty44) || !robust44(cx44, cy44)) continue;
            const dd44 = dist(u.x, u.y, cx44, cy44);
            if (dd44 < shBd44) { shBd44 = dd44; sh44 = [cx44, cy44]; }
          }
        }
        if (sh44) { goal = sh44; arriveR = FP * 1.5; }
        else {
          const fl44 = [nearFlank, farFlank].filter(Boolean).sort((x, y) => dist(y.x, y.y, near44.x, near44.y) - dist(x.x, x.y, near44.x, near44.y))[0];
          if (fl44) { goal = [fl44.x, fl44.y]; arriveR = FP * 2; }
        }
      }
    }
  }
  if (!goal && tgt) { goal = [tgt.x, tgt.y]; arriveR = FP * 12; }
  // v44 scout yield: a scout wedged head-on against a friendly MBT
  // (both creeping, neither passing) sidesteps perpendicular so the
  // MBT's lane opens (starter 3428989595: MBT+scout static 250t
  // while the enemy MBT won the shell race)
  if (false && goal && hpFrac < 0.5 && Math.abs(u.speed) < 1200) {
    const blocker44 = friends.find(f => f.id !== u.id && f.kind === "mbt" && distT(u.x, u.y, f.x, f.y) < 3);
    if (blocker44) {
      const ba44 = angleTo(u.x, u.y, blocker44.x, blocker44.y);
      const side44 = Math.sin(((angleTo(u.x, u.y, goal[0], goal[1]) - ba44) / FULL) * 2 * Math.PI) > 0 ? 1 : -1;
      const rad44 = ((ba44 + side44 * (FULL / 4)) / FULL) * 2 * Math.PI;
      goal = [u.x + Math.cos(rad44) * FP * 4, u.y + Math.sin(rad44) * FP * 4]; arriveR = FP * 1;
    }
  }
  // v48 flank finish (scout): close on the holder and MG it down
  // (APC hp<=34 is under the scoutWeapons badMatch hp gate)
  if (ffScout48) { goal = [ffScout48.holder.x, ffScout48.holder.y]; arriveR = FP * 7; }
  if (ctx.search48 && ctx.search48.unitId === u.id && !ffScout48) { goal = ctx.search48.goal; arriveR = FP * 3; }
  // v48 scout un-park: a scout static 45t+ inside enemy armour range
  // is a free volley target (4d4e g1 scout#7 parked (71.6,64.6),
  // died@440). Sidestep: rotate around the contested objective at
  // the same radius fraction (contest kept), else fall back toward
  // the nearest friendly MBT. Weapons keep firing (not fleeing).
  {
    const sPk48 = st(u);
    const armNearPk48 = o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc" || c.kind === "missile") && distT(u.x, u.y, c.x, c.y) <= 18) || ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 200 && distT(u.x, u.y, m.x, m.y) <= 18);
    // v48b scope: 3+ MBT-kind mass only — the unscoped sidestep broke
    // mirror brawler trades (3964193037/3668339987: centre scout
    // contesting static is part of the winning trade vs 2MBT drafts)
    const mbtMass48 = ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 600).length >= 3;
    if (Math.abs(u.speed) < 800 && armNearPk48 && mbtMass48 && !ffScout48) sPk48.park48 = (sPk48.park48 || 0) + dt49; else sPk48.park48 = 0;
    if ((sPk48.park48 || 0) >= 60) {
      sPk48.park48 = 0;
      const obPk48 = [centre, nearFlank, farFlank].filter(Boolean).find(ob => dist(u.x, u.y, ob.x, ob.y) <= ob.radius + FP * 2);
      if (obPk48) {
        const aPk48 = Math.atan2(u.y - obPk48.y, u.x - obPk48.x), rPk48 = Math.max(FP * 2, dist(u.x, u.y, obPk48.x, obPk48.y));
        let gPk48 = null;
        for (const offPk48 of [0.8, -0.8, 1.6, -1.6]) {
          const cxPk48 = obPk48.x + Math.cos(aPk48 + offPk48) * rPk48, cyPk48 = obPk48.y + Math.sin(aPk48 + offPk48) * rPk48;
          const [txPk48, tyPk48] = tileOf(cxPk48, cyPk48);
          if (passAt(txPk48, tyPk48)) { gPk48 = [cxPk48, cyPk48]; break; }
        }
        if (gPk48) { goal = gPk48; arriveR = FP * 1.2; }
      } else if (mbt) { goal = [mbt.x, mbt.y]; arriveR = FP * 8; }
    }
  }
  // v49 inside-radius nudge: a centre-duty scout parked just outside the
  // radius scores nothing (9284 family) — drive to the centre point.
  if (goal && duty === "centre" && centre && centreOpen && !ffScout48 && tickNow > 1500) {
    const dC49 = dist(u.x, u.y, centre.x, centre.y);
    if (dC49 > centre.radius && dC49 <= centre.radius + FP * 4 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 20)) { goal = [centre.x, centre.y]; arriveR = FP * 0.5; }
  }
  if (goal) moveToward(u, goal, arriveR, order, { friends });
  // v8: weapons hull-aim must not turn a fleeing scout back toward its pursuer
  const navSteer = order.steer;
  scoutWeapons(u, order, ctx, tgtEff48);
  // v26: a tasked scout in its flank arrival zone keeps nav steer — gun-aim
  // at a centre target dragged the holding scout out of F1 toward centre
  // (83ba g1 t2125-2225: goal F1 centre, hull drove to dC 6). Fire still
  // checks alignment; only steering is kept.
  const taskOb = myFlankTask ? objectives[myFlankTask.idx] : null;
  const inArrival = taskOb && distT(u.x, u.y, taskOb.x, taskOb.y) <= taskOb.radius / FP + 8;
  // v26: same protection for the centre-duty contester vs 2+ armour with no
  // missile/drone in play — gun-aim at a flank scout 26t away dragged it out
  // of centre while an enemy MBT held the radius (83ba g1 t2550-2950).
  // Excluded under drone/missile threat: the scout's MG alignment is the
  // drone kill (hunter gate flips), and vs a lone MBT it is the contest
  // (starter seed 1549107668).
  // Scoped to MBT-supported contests: with friendly armour at the band the
  // scout's job is denial presence; alone vs armour its MG alignment is
  // damage (brawler/holder gate cost when unscoped).
  // Two-MBT scope: vs 2 MBTs the centre scout is denial presence (83ba);
  // vs MBT+APC its MG alignment kills the APC/scout (holder 2950288811).
  const enemyMbtsInCentre = ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && m.speed < 2500 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6).length;
  // Vs 2 enemy scouts in centre the scout's MG is the contest (starter
  // 1401181143: nav-steer let both Escouts live and centre leaked).
  const enemyScoutsInCentre = ctx.memList.filter(m => m.kind === "scout" && tickNow - m.last < 200 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6).length;
  const centreContesting = tickNow >= 600 && duty === "centre" && centre && enemyMbtsInCentre >= 2 && (enemyScoutsInCentre <= 1 || (tgt && tgt.hpFrac > FP * 0.3)) && !droneThreat && !missileThreat && ctx.mbtSupportNearCentre && tgt && tgt.kind !== "mbt" && tgt.kind !== "apc" && distT(u.x, u.y, centre.x, centre.y) <= centre.radius / FP + 4;
  // v26: tasked scout in transit — aim at a target outside the task zone
  // must not drag it off the route (497 g1: relief scout swept out of F2
  // toward centre targets; 83ba: tasked scout exited F1 the same way).
  const transitDrag = taskOb && !myFlankTask.arrivedAt && tgt && distT(tgt.x, tgt.y, taskOb.x, taskOb.y) > taskOb.radius / FP + 8;
  // v32: transitDrag was computed but never applied — gun-aim at centre
  // armour targets overwrote nav steer every tick, so a flank-tasked scout
  // circled the centre and never reached its flank (da79 g2: task from
  // ~t700, scout stayed dC5-11, F1 leaked 1935t, task nav-failed ~t1450).
  // Drone targets keep aim steer (MG alignment is the drone kill).
  // v33: during a close-kill (soft holder in gun range at the tasked
  // flank) weapons steer must align the hull or the MG never fires;
  // the goal is already clamped inside the radius, so aim steer cannot
  // drag the scout out of the contest.
  const closeKill33 = taskOb && st(u).closeKill33 && tickNow - st(u).closeKill33 <= 5 && tgt && (tgt.kind === "scout" || tgt.kind === "drone" || tgt.kind === "engineer") && distT(u.x, u.y, tgt.x, tgt.y) <= 18 && dist(tgt.x, tgt.y, taskOb.x, taskOb.y) <= taskOb.radius + FP * 2;
  if (fleeing || (inArrival && !closeKill33) || centreContesting || (transitDrag && tgt.kind !== "drone")) order.steer = navSteer;
}

function apcLogic(u, order, ctx) {
  const { o, centre, centreOpen, hpFrac, friends, mbt, focus } = ctx;
  const spec = R.units.apc;
  // APC is the centre occupier: 2x capture rate, hp110, faster than an MBT (0.225 vs 0.175
  // tiles/tick) so it can kite armour inside the radius instead of trading head-on.
  let goal = null, arriveR = FP * 1.0;
  // v32: an APC with a flank task contests that flank (scout32 fallback pick);
  // the central task filter recalls it on centre emergency / armour arrival.
  const apcFlankTask = (ctx.flankTasks || []).find(t => t.unitId === u.id) || null;
  if (apcFlankTask && objectives[apcFlankTask.idx]) {
    const fob = objectives[apcFlankTask.idx];
    goal = distT(u.x, u.y, fob.x, fob.y) <= fob.radius / FP ? occupierGoal(u, fob, true, 0, 0.92) : [fob.x, fob.y];
  } else if (centre) {
    if (tickNow < centreOpens - 30) { goal = centre.stagePt; arriveR = FP * 1.5; }
    else {
      const reliefInside = friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius);
      if (hpFrac < 0.2 && reliefInside && mbt) { goal = [mbt.x, mbt.y]; arriveR = FP * 6; }
      else {
        const threatened = ctx.enemyArmourInCentre > 0 || (ctx.enemyArmourNearCentre > 0 && !ctx.mbtSupportNearCentre);
        goal = occupierGoal(u, centre, threatened);
      }
    }
  }
  if (goal) moveToward(u, goal, arriveR, order, { friends });
  // weapons: soft targets + drones (antiAir), MBTs only when finishing or rear-facing
  const tgt = pickScoutTarget(u, ctx) || focus;
  if (tgt) {
    const d = dist(u.x, u.y, tgt.x, tgt.y);
    const flight = Math.max(1, Math.round(d / spec.gun.shellSpeed));
    const aim = predictPos(tgt, flight);
    const frontal = Math.abs(angDiff(tgt.heading, angleTo(tgt.x, tgt.y, u.x, u.y))) < 700;
    const badMatch = tgt.kind === "mbt" && frontal && tgt.hpFrac > FP * 0.3 && d > FP * 6;
    if (!badMatch) {
      const dd = angDiff(u.heading, angleTo(u.x, u.y, aim[0], aim[1]));
      order.steer = clamp(Math.round((dd / spec.turnRate) * FP), -FP, FP);
      order.aimAt = [Math.round(aim[0]), Math.round(aim[1])];
      if (u.reload === 0 && d <= spec.gun.maxRange && Math.abs(dd) <= 110) {
        if (!lineBlocked(u.x, u.y, aim[0], aim[1]) && !friendlyInLane(u, aim[0], aim[1], friends)) {
          order.fire = [Math.round(aim[0]), Math.round(aim[1])];
        }
      }
    }
  }
}

function genericLogic(u, order, ctx) {
  // fallback for unexpected kinds (should not happen with our draft)
  const { focus, centre, friends } = ctx;
  const spec = R.units[u.kind];
  const goal = centre ? [centre.x, centre.y] : enemySpawnPt;
  moveToward(u, goal, FP * 2, order, {});
  if (focus && spec.gun.mode === "direct") {
    const d = dist(u.x, u.y, focus.x, focus.y);
    order.aimAt = [focus.x, focus.y];
    if (u.reload === 0 && d <= spec.gun.maxRange && !friendlyInLane(u, focus.x, focus.y, friends)) order.fire = [focus.x, focus.y];
  }
}
