const FP = 65536;
const FULL = 4096;
const DRAFT_PICK = ["mbt", "mbt", "scout", "scout"];
let R = null;
let MAP = null;
let SIDE = 0;
let W = 0, H = 0;
let pass = null;
let cost = null;
let groundH = null;
let objectives = [];
let centreIdx = -1, nearFlankIdx = -1, farFlankIdx = -1;
let spawnPt = [0, 0], enemySpawnPt = [0, 0];
let centreOpens = 500;
let coverTiles = [];
let memory = new Map();
let seen41 = new Map();
let unitState = new Map();
let repathQueue = [];
let tickNow = 0;
let centreHeldSince = -1;
let objHeldSince = [];
let lastCentreContact = -999;
let lastScoreVal = 0, lastScoreTick = 0;
let flankQuietSince = -1;
let flankTasks = [];
let pairTgt48Id = null;
  let flankFinishCache48 = null, flankFinishTick48 = -999;
let pairTgt48Last = -999;
let flankTaskFail = null;
let flankDeaths = {};
let seenEnemyKinds34 = new Set();
let flankLeakCum34 = {};
let centreEmptySince = -1;
let blindShells = 0;
let dutyIds = null;
let clearDist = null;
let wedgeUntil = new Map();
let wedgeArr = null;
function wedgeSet(idx, until) { wedgeUntil.set(idx, until); if (wedgeArr) wedgeArr[idx] = until; }
function wedgeDel(idx) { wedgeUntil.delete(idx); if (wedgeArr) wedgeArr[idx] = 0; }
function wedgeClear() { wedgeUntil.clear(); if (wedgeArr) wedgeArr.fill(0); }
let usHeldCentreSince = -1;
let lastShellTick = -9999;
let lastShellImpact = null;
let prevFriendHp = new Map();
let blindFire = null;
let bigDrops44 = [];
let strongSig44Tick = -1e9;
let hpHist42 = new Map();
let blindHit47 = null;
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
  return [Math.cos(r) * c.speed, Math.sin(r) * c.speed];
}
function predictPos(c, ticks) {
  const v = velOf(c);
  return [c.x + v[0] * ticks, c.y + v[1] * ticks];
}
const DIRS = [[1, 0, 10], [-1, 0, 10], [0, 1, 10], [0, -1, 10], [1, 1, 14], [1, -1, 14], [-1, 1, 14], [-1, -1, 14]];
const DIRSX = [1, -1, 0, 0, 1, 1, -1, -1], DIRSY = [0, 0, 1, -1, 1, -1, 1, -1], DIRSC = [10, 10, 10, 10, 14, 14, 14, 14];
let aG = null, aCame = null, aClosed = null, aHeapF = null, aHeapI = null, aTouched = null, aTouchedN = 0;
let lastAstarGuard = 0;
let tickExpansions46 = 0;
let lastTick49 = null, dt49 = 1;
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
  const passL = pass, costL = cost, cdL = clearDist, gL = aG, cameL = aCame, closedL = aClosed;
  const heapF = aHeapF, heapI = aHeapI, wedgeL = wedgeArr, WL = W, HL = H;
  const kH = MAP.family === "city" ? 11 : 8;
  const sIdx = sy * WL + sx, gIdx = gy * WL + gx;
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
      if (unitBlock && nIdx !== gIdx && unitBlock.has(nIdx)) continue;
      if (dx !== 0 && dy !== 0 && (passL[cy * WL + nx] !== 1 || passL[ny * WL + cx] !== 1)) continue;
      if (closedL[nIdx]) continue;
      const cdv = cdL[nIdx];
      if (minClearDist > 0 && nIdx !== gIdx && cdv < minClearDist) continue;
      let extra = cdv < 2.4 ? Math.round((2.4 - cdv) * 14) : 0;
      if (wedgeL[nIdx] > tickNow) extra += 900;
      const ng = gCur + Math.round((costL[nIdx] * DIRSC[di]) / 10) + extra;
      if (ng < gL[nIdx]) {
        if (gL[nIdx] === 0x3fffffff && closedL[nIdx] === 0) aTouched[aTouchedN++] = nIdx;
        gL[nIdx] = ng;
        cameL[nIdx] = cur;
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
  if (!result && bestIdx !== sIdx) result = buildPath(bestIdx);
  lastAstarGuard = guard; tickExpansions46 += guard;
  return result;
}
function lineBlocked(ax, ay, bx, by) {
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
    if (cls === 6 || cls === 8) return true;
    if (cls === 1) {
      const id = ty * W + tx;
      if (id !== lastForest) { forestTiles++; lastForest = id; if (forestTiles >= 4) return true; }
    }
    const lineH = hA + (hB - hA) * t + 6;
    if (heightAt(tx, ty) > lineH + 14) return true;
  }
  return false;
}
function friendlyLaneBlock45(u, tx, ty, friends, targetRadius, stall) {
  const d = dist(u.x, u.y, tx, ty);
  if (d < FP) return false;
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
    for (let ty = 0; ty < H; ty++) for (let tx = 0; tx < W; tx++) {
      const i = ty * W + tx;
      if (!pass[i]) continue;
      let adj = 0;
      for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]]) {
        if (!passAt(tx + dx, ty + dy)) adj++;
      }
      if (adj) cost[i] += adj * 3;
    }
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
      o.spotTiles = o.fireTiles.filter(t => !lineBlocked(t[0], t[1], o.x, o.y));
      if (!o.spotTiles.length) o.spotTiles = o.fireTiles.slice(0, 3);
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
  const s = st(u);
  const d = dist(u.x, u.y, goal[0], goal[1]);
  const onFullPath = !!(s.path && s.goalTile && s.path.length && s.path[s.path.length - 1][0] === s.goalTile[0] && s.path[s.path.length - 1][1] === s.goalTile[1]);
  const rush33 = !!opts.rush33;
  const rush38 = rush33 || !!opts.rush38;
  const flankNav = (!!s.flankNav && (d <= FP * 22 || s.navEscalate || (s.partialN || 0) >= 1 || onFullPath)) || rush38;
  if (d <= arriveR) { order.throttle = 0; s.stuckSince = tickNow; s.anchorX = u.x; s.anchorY = u.y; return true; }
  if (s.anchorX === undefined || dist(u.x, u.y, s.anchorX, s.anchorY) > FP * 1.2) {
    s.anchorX = u.x; s.anchorY = u.y; s.stuckSince = tickNow;
  }
  if (tickNow - (s.stuckSince || 0) > 45 && tickNow >= (s.escapeUntil || 0)) {
    const esc = pickEscape(u, goal, opts && opts.friends);
    if (esc) { s.escapeGoal = esc; s.escapeUntil = tickNow + 30; s.path = null; s.lastRepath = -999; }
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
  const goalChanged = !s.goalTile || Math.abs(s.goalTile[0] - gtx) + Math.abs(s.goalTile[1] - gty) > 3;
  const pathDone = !s.path || s.pi >= s.path.length;
  if ((goalChanged || pathDone || tickNow - s.lastRepath > 140) && !repathQueue.includes(u.id)) repathQueue.push(u.id);
  s.pendingGoal = [gtx, gty];
  if (s.viaGoal) {
    if (dist(u.x, u.y, s.viaGoal[0], s.viaGoal[1]) < FP * 2) {
      if (s.viaD0 !== undefined && d > s.viaD0 - FP * 3) { s.navEscalate = 1; s.stepCycles = 1; s.path = null; s.lastRepath = -999; }
      else s.stepCycles = 0;
      s.viaGoal = null; s.progD = undefined;
    }
    else goal = s.viaGoal;
  }
  if (d > FP * 6) {
    if (flankNav && s.path && s.pi > (s.progPi || 0)) { s.progPi = s.pi; s.progD = d; s.progT = tickNow; }
    if (s.path && s.pi < (s.progPi || 0)) s.progPi = s.pi;
    if (s.progD === undefined || d < s.progD - FP * 3) { s.progD = d; s.progT = tickNow; s.stepGoal = null; s.stepCycles = 0; }
    else if (tickNow - (s.progT || 0) > (flankNav ? 300 : 130) && tickNow >= (s.stepUntil || 0)) {
      s.progT = tickNow; s.progD = d;
      s.stepCycles = (s.stepCycles || 0) + 1;
      const [utx, uty] = tileOf(u.x, u.y);
      if (s.stepCycles >= 2) {
        wedgeClear();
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
        else s.navEscalate = 1;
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
  let wp = goal;
  let tightNav = false;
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
      let abeam = false;
      const abeamR = flankNav ? FP * Math.max(2.5, Math.min(6, turnR0 * 1.3)) : 0;
      if (dWp < abeamR && s.pi + 1 < s.path.length) {
        const c2 = tileCentre(s.path[s.pi + 1][0], s.path[s.pi + 1][1]);
        abeam = (c[0] - u.x) * (c2[0] - u.x) + (c[1] - u.y) * (c2[1] - u.y) < 0;
      }
      if (s.wpTrackPi !== s.pi) { s.wpTrackPi = s.pi; s.wpMinD = dWp; }
      else if (dWp < s.wpMinD) s.wpMinD = dWp;
      const passedClosest = flankNav && s.wpMinD < abeamR && dWp > s.wpMinD + FP * 0.5;
      if (dWp < capR || abeam || passedClosest) { s.pi++; s.piTrack = s.pi; s.piSince = tickNow; s.piX = u.x; s.piY = u.y; s.piTravel = 0; s.wpTrackPi = -1; } else break;
    }
    if (s.pi < s.path.length) {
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
      tightNav = flankNav ? curClear <= hullR + 0.55 : curClear < hullR + 0.55;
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
      if (dist(u.x, u.y, goal[0], goal[1]) < FP * 3) wp = goal;
    }
  }
  const spec = R.units[u.kind];
  let want = angleTo(u.x, u.y, wp[0], wp[1]);
  if (opts && opts.reverse) want = (want + FULL / 2) & (FULL - 1);
  const dd = angDiff(u.heading, want);
  order.steer = clamp(Math.round((dd / spec.turnRate) * FP), -FP, FP);
  let cap = (opts && opts.speedCap) || 1;
  if (tickNow < (s.orbitCapUntil || 0)) cap = Math.min(cap, 0.5);
  if (tightNav) cap = Math.min(cap, 0.45);
  for (const f of (opts && opts.friends) || []) {
    if (f.id === u.id || !f.alive) continue;
    const fd = dist(u.x, u.y, f.x, f.y);
    if (fd < FP * 2.0 && Math.abs(angDiff(u.heading, angleTo(u.x, u.y, f.x, f.y))) < 500) { cap = Math.min(cap, 0.3); break; }
  }
  let thr = rush38
    ? (Math.abs(dd) > 700 ? Math.round(FP * 0.5) : Math.abs(dd) > 300 ? Math.round(FP * 0.85) : FP)
    : (Math.abs(dd) > 700 ? Math.round(FP * 0.25) : Math.abs(dd) > 300 ? Math.round(FP * 0.6) : FP);
  order.throttle = Math.round(thr * cap) * (opts && opts.reverse ? -1 : 1);
  if (u.blocked) {
    s.lastBlockedTick = tickNow;
    s.backoffUntil = tickNow + 10; s.backoffSteer = (u.id % 2 ? FP : -FP);
    const hrad = (u.heading / FULL) * 2 * Math.PI;
    const [btx, bty] = tileOf(u.x + Math.cos(hrad) * FP * 1.2, u.y + Math.sin(hrad) * FP * 1.2);
    if (inMap(btx, bty)) wedgeSet(bty * W + btx, tickNow + 350);
    if (s.path && s.pi < s.path.length) {
      const wc = tileCentre(s.path[s.pi][0], s.path[s.pi][1]);
      if (dist(u.x, u.y, wc[0], wc[1]) < FP * 3) {
        const key = s.path[s.pi][1] * W + s.path[s.pi][0];
        if (s.wpKey === key) s.wpBlockN = (s.wpBlockN || 0) + 1; else { s.wpKey = key; s.wpBlockN = 1; }
        if (s.wpBlockN >= 3) { wedgeSet(key, tickNow + 900); s.wpBlockN = 0; if (flankNav) { s.pi++; s.piTrack = s.pi; s.piSince = tickNow; s.piX = u.x; s.piY = u.y; s.piTravel = 0; s.orbitCapUntil = tickNow + 60; } }
      }
    }
    if (!flankNav) { s.path = null; s.lastRepath = -999; }
    if (tickNow - (s.blockWinStart || 0) > 140) { s.blockWinStart = tickNow; s.blockN = 0; }
    s.blockN = (s.blockN || 0) + 1;
    if (s.blockN >= 3) { s.stuckSince = tickNow - 100; }
  }
  if (tickNow < s.backoffUntil) { order.throttle = -Math.round(FP * 0.7); order.steer = s.backoffSteer; }
  return false;
}
function doRepaths(unitsById) {
  if (!repathQueue.length) return;
  const id = repathQueue.shift();
  const u = unitsById.get(id);
  if (!u || !u.alive) return;
  const s = st(u);
  if (!s.pendingGoal) return;
  const [sx, sy] = tileOf(u.x, u.y);
  const unitBlock44 = null;
  for (const f44 of unitBlock44 ? unitsById.values() : []) {
    if (!f44.alive || f44.id === u.id || (R.units[f44.kind] && R.units[f44.kind].air)) continue;
    const [fx44, fy44] = tileOf(f44.x, f44.y);
    if (inMap(fx44, fy44)) unitBlock44.add(fy44 * W + fx44);
  }
  const minClear = (R.units[u.kind].radius || FP / 2) / FP + 0.6;
  const stickyEsc = !!(s.flankNav && s.stickyGoal && s.stickyGoal[0] === s.pendingGoal[0] && s.stickyGoal[1] === s.pendingGoal[1]);
  const escalated = s.navEscalate || stickyEsc;
  const capMul = escalated ? 3 : 1;
  const endDist = (path) => path && path.length ? Math.hypot(path[path.length - 1][0] - s.pendingGoal[0], path[path.length - 1][1] - s.pendingGoal[1]) : 1e9;
  const midClear = (R.units[u.kind].radius || FP / 2) / FP + 0.1;
  let p = null;
  if (escalated) {
    p = astar(sx, sy, s.pendingGoal[0], s.pendingGoal[1], s.escMinNext ? minClear : midClear, capMul, unitBlock44);
    if (endDist(p) > 5) s.escMinNext = s.escMinNext ? 0 : 1; else s.escMinNext = 0;
    if (s.flankNav && endDist(p) > 5 && lastAstarGuard < 200 && tickExpansions46 < 1500) {
      const pAlt = astar(sx, sy, s.pendingGoal[0], s.pendingGoal[1], s.escMinNext ? minClear : midClear, capMul, unitBlock44);
      if (endDist(pAlt) < endDist(p)) p = pAlt;
      if (endDist(p) > 5) s.escMinNext = s.escMinNext ? 0 : 1; else s.escMinNext = 0;
    }
  } else {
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
    p = goalEntry ? astar(sx, sy, s.pendingGoal[0], s.pendingGoal[1], minClear, MAP.family === "city" ? 0.5 : capMul, unitBlock44) : null;
    if (endDist(p) > 5 && tickExpansions46 <= 1400) {
      const pMid = astar(sx, sy, s.pendingGoal[0], s.pendingGoal[1], midClear, tickExpansions46 >= 1000 ? 0.6 : capMul, unitBlock44);
      if (endDist(pMid) < endDist(p)) p = pMid;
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
  if (!o.canMove) return { units: [] };
  const friends = o.units.filter(u => u.alive);
  const byId = new Map(o.units.map(u => [u.id, u]));
  for (const c of o.contacts) { memory.set(c.id, { ...c, last: tickNow }); seen41.set(c.id, { ...c, last: tickNow }); }
  let _drones44 = 0, _armour44 = 0, _missile44 = false;
  for (const m of seen41.values()) { if (m.kind === "drone") _drones44++; else if (m.kind === "mbt" || m.kind === "apc") _armour44++; else if (m.kind === "missile") _missile44 = true; }
  const draftOk44 = seen41.size >= 4 || (_drones44 >= 2 && _armour44 === 0) || (tickNow - strongSig44Tick < 700 && _armour44 >= 2 && _drones44 === 0) || (_missile44 && _armour44 >= 2);
  for (const [id, m] of seen41) if (tickNow - m.last > 1500) seen41.delete(id);
  for (const [id, m] of memory) if (tickNow - m.last > (m.kind === "missile" ? 1200 : 500)) memory.delete(id);
  doRepaths(byId);
  {
    const liveMissile = o.contacts.some(c => c.kind === "missile");
    const droneSeen = o.contacts.some(c => c.kind === "drone") || [...memory.values()].some(m => m.kind === "drone" && tickNow - m.last < 300);
    const armourNear42 = o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && o.units.some(f => f.alive && (f.kind === "mbt" || f.kind === "apc") && distT(f.x, f.y, c.x, c.y) <= 26));
    for (const u of o.units) {
      const cur = u.alive ? u.hp : 0;
      const prev = prevFriendHp.get(u.id);
      if (u.kind === "mbt" || u.kind === "apc") {
        let hist = hpHist42.get(u.id);
        if (!hist) { hist = []; hpHist42.set(u.id, hist); }
        hist.push(cur);
        if (hist.length > 121) hist.shift();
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
      if (prev !== undefined && (u.kind === "mbt" || u.kind === "apc") && !liveMissile) {
        const drop44 = prev - cur;
        if (drop44 >= 42) {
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
  for (const m44 of [...memory.values()]) {
    if (R.units[m44.kind] && R.units[m44.kind].air) continue;
    if (o.contacts.some(c => c.id === m44.id)) continue;
    const hp45d = (m44.hpFrac / FP) * ((R.units[m44.kind] && R.units[m44.kind].hp) || 100);
    const near45 = friends.some(f => f.alive && !(R.units[f.kind] && R.units[f.kind].air) && distT(f.x, f.y, m44.x, m44.y) <= (hp45d <= 5 ? 10 : 4) && losClear44(f.x, f.y, m44.x, m44.y, (R.units[f.kind] && R.units[f.kind].sensor) || 20));
    if (near45 && ((hp45d <= 5 && tickNow - m44.last > 30) || (m44.hpFrac <= FP * 0.25 && tickNow - m44.last > 150))) memory.delete(m44.id);
  }
  const memList = [...memory.values()];
  for (const m of memList) seenEnemyKinds34.add(m.kind);
  if (o.incoming && o.incoming.length) { lastShellTick = tickNow; lastShellImpact = [o.incoming[0].x, o.incoming[0].y]; }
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
  if (dutyIds.centre >= 0 && !aliveById(dutyIds.centre)) {
    dutyIds.centre = dutyIds.flank >= 0 && aliveById(dutyIds.flank) ? dutyIds.flank : -1;
    if (dutyIds.centre === dutyIds.flank) dutyIds.flank = -1;
  }
  if (dutyIds.mbtP >= 0 && !aliveById(dutyIds.mbtP)) { dutyIds.mbtP = dutyIds.mbtS; dutyIds.mbtS = -1; }
  { const p44 = aliveById(dutyIds.mbtP), s44 = aliveById(dutyIds.mbtS);
    if (p44 && s44 && p44.hp / p44.maxHp < 0.35 && s44.hp / s44.maxHp > p44.hp / p44.maxHp + 0.3 && (tickNow - strongSig44Tick < 900 || (missileMem && tickNow - missileMem.last < 900))) { dutyIds.mbtP = s44.id; dutyIds.mbtS = p44.id; } }
  const centreDuty = dutyIds.centre >= 0 ? aliveById(dutyIds.centre) : null;
  const flankDuty = dutyIds.flank >= 0 ? aliveById(dutyIds.flank) : null;
  const mbtPrimary = dutyIds.mbtP >= 0 ? aliveById(dutyIds.mbtP) : mbt;
  const mbtSecondary = dutyIds.mbtS >= 0 ? aliveById(dutyIds.mbtS) : null;
  const dutyOf = (u) => u === centreDuty ? "centre" : u === flankDuty ? "flank" : "support";
  const usInCentre = centre ? friends.some(u => dist(u.x, u.y, centre.x, centre.y) <= centre.radius) : false;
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
      eta = Math.max(eta, (s.path.length - s.pi) * 1.15 / 0.16);
    }
    if (s) {
      if (s.rateT === undefined || tickNow - s.rateT >= 50) {
        if (s.rateD !== undefined) s.rate = Math.min(0.2, Math.max(0.02, (s.rateD - dEdge) / Math.max(1, tickNow - s.rateT)));
        s.rateD = dEdge; s.rateT = tickNow;
      }
      if (s.rate && dEdge > 6) eta = Math.max(eta, dEdge / s.rate);
    }
    if (s && s.goalTile && Math.hypot(s.goalTile[0] * FP - centre.x, s.goalTile[1] * FP - centre.y) > FP * 22) eta = Math.max(eta, 160);
    return Math.min(400, eta);
  };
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
    const pairDist = distT(other.x, other.y, u.x, u.y);
    const paired = pairDist <= 16;
    const otherCrippled = other.hp < 40 && !otherInside;
    const ready = otherInside || (!otherCrippled && (eta <= 70 || (pairDist <= 26 && laneClear)));
    const otherInBand34 = centre && dist(other.x, other.y, centre.x, centre.y) <= centre.radius + FP * 16;
    const otherWaitSince34 = unitState.get(other.id)?.commitWaitSince || 0;
    const otherWaiting34 = otherWaitSince34 > 0 && capThreat34;
    const eta34 = (!otherCrippled && otherInBand34 && pairDist <= 20 && otherWaiting34) ? Math.min(eta, 140) : eta;
    mbtSupport.set(u.id, { ready, eta: eta34, otherAlive: !otherCrippled });
  }
  const centreDutyInside = !!(centreDuty && centre && dist(centreDuty.x, centreDuty.y, centre.x, centre.y) <= centre.radius);
  if (myScore !== lastScoreVal) { lastScoreVal = myScore; lastScoreTick = tickNow; }
  const scoreFrozen = tickNow - lastScoreTick > 240 && tickNow > 300;
  if (nearFlank && armorCountNear(nearFlank, FP * 10) === 0) { if (flankQuietSince < 0) flankQuietSince = tickNow; } else flankQuietSince = -1;
  const flankQuiet = flankQuietSince >= 0 && tickNow - flankQuietSince > 60;
  const centrePush = centreOpen && (!usInCentre || !!centreLeak || scoreFrozen);
  const centreVacant = centreOpen && !usInCentre && centreState && centreState.state === "empty";
  const handover = centreOpen && !usInCentre && (!!centreLeak || scoreFrozen);
  if (centreOpen && !usInCentre && centreLeak) { if (centreEmptySince < 0) centreEmptySince = tickNow; } else centreEmptySince = -1;
  const centreEmptyDur = centreEmptySince >= 0 ? tickNow - centreEmptySince : 0;
  const artyMemShared = memList.filter(m => m.kind === "artillery" && tickNow - m.last < 600)
    .sort((a, b) => (a.x - centre.x) ** 2 + (a.y - centre.y) ** 2 - ((b.x - centre.x) ** 2 + (b.y - centre.y) ** 2))[0] || null;
  const wideEnemyArmourNearCentre = centre ? memList.filter(m => tickNow - m.last < 320 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 14).length : 0;
  const centreEmergency = centreOpen && !usInCentre && (!!centreLeak || scoreFrozen);
  const enemyAliveEst = new Set(memList.filter(m => tickNow - m.last < 300 && m.hpFrac > 0).map(m => m.id)).size;
  const unitAdv = friends.length - enemyAliveEst;
  const insideCentre = (u) => centre && dist(u.x, u.y, centre.x, centre.y) <= centre.radius;
  const armourClosingCentre = centre ? memList.some(m => tickNow - m.last < 160 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 16 && objectives.every((ob, i) => i === centreIdx || dist(m.x, m.y, ob.x, ob.y) > ob.radius)) : false;
  const centreSafeForFlank = centreOpen && !centreEmergency && enemyArmourInCentre === 0 && !armourClosingCentre && (usInCentre || (centreState && centreState.owner === SIDE));
  const sustainedFlanks = [];
  const reliefTradeRisk = enemyArmourInCentre >= 1 && friends.filter(f => f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16).length <= enemyArmourInCentre;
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
  const ourRate = objectives.reduce((s, ob, i) => s + ((objState[i] && objState[i].owner === SIDE && objState[i].state === "held") ? ob.weight : 0), 0);
  const enRate = leaks.reduce((s, l) => s + l.rate, 0);
  const netRate = ourRate - enRate;
  const raceAhead = netRate > 0 && lead > 0;
  const advForDispatch = friends.length - Math.max(enemyAliveEst, sustainedFlanks.length);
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
  const holderHpOf = (h) => h ? h.hpFrac / FP : 1;
  const soloOkV22 = (u, wf) => {
    if (!raceAhead) return true;
    const h = holderOf(wf.ob);
    if (h && !holderIsArmour(h)) return true;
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
    const holderAlive = tob && memList.some(m => tickNow - m.last < 240 && dist(m.x, m.y, tob.x, tob.y) <= tob.radius + FP * 4);
    const stillLeaking = leaks.some(l => l.idx === t.idx);
    const arrived = tu && tob && dist(tu.x, tu.y, tob.x, tob.y) <= tob.radius;
    if (arrived) t.arrivedAt = t.arrivedAt || tickNow;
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
          s2.navEscalate = 1; s2.escMinNext = 0; s2.path = null; s2.lastRepath = -999; s2.stepGoal = null; s2.viaGoal = null;
          if (!repathQueue.includes(tu.id)) repathQueue.push(tu.id);
        }
      } else t.nearSince = 0;
    }
    const mbtCentreThreat = centreEmergency || enemyArmourInCentre > 0 || armourClosingCentre;
    if (!tu) {
      const h = tob ? holderOf(tob) : null;
      if (holderIsArmour(h)) flankDeaths[t.idx] = { tick: tickNow, hpFrac: holderHpOf(h) };
      return false;
    }
    if (!holderAlive && !stillLeaking && !(t.relief && lead < 0)) return false;
    if (tu && tu.kind === "mbt" && tob && t.bestDT45 && tickNow - t.bestDT45 > 150 && !t.arrivedAt) {
      const swap45 = friends.find(f => f.id !== tu.id && f.kind === "mbt" && f.alive && f.hp / f.maxHp >= 0.3 && !flankTasks.some(x => x.unitId === f.id) && dist(f.x, f.y, tob.x, tob.y) < dist(tu.x, tu.y, tob.x, tob.y) - FP * 2);
      if (swap45) { t.unitId = swap45.id; t.since = tickNow; t.bestD45 = null; t.bestDT45 = tickNow; t.swapped45 = true; t.deadline = tickNow + 400 + Math.round(dist(swap45.x, swap45.y, tob.x, tob.y) / FP) * 12; const ss45 = st(tu); ss45.flankVia45 = null; ss45.flankBest45 = null; }
    }
    if (tob && flankArmourN(tob) >= 2) {
      const partner = t.partnerId != null ? aliveById(t.partnerId) : null;
      const taskHp = (tu.hp / tu.maxHp) + (partner ? partner.hp / partner.maxHp : 0);
      if (tu.kind === "scout" && !partner) return false;
      if (flankArmourHp(tob) > taskHp * (t.partnerId != null ? 1.35 : 1.15)) return false;
    }
    if (t.scout32 && tob && (centreEmergency || flankArmourN(tob) >= 1 || holderIsArmour(holderOf(tob)))) return false;
    if (t.apc40 && tob && (centreEmergency || flankArmourN(tob) >= 2 || (holderOf(tob) && holderOf(tob).kind === "mbt"))) return false;
    if (t.partnerId != null && !aliveById(t.partnerId) && raceAhead) {
      const h = tob ? holderOf(tob) : null;
      if ((holderIsArmour(h) || !h) && !soloOkV22(tu, { idx: t.idx, ob: tob })) return false;
    }
    if (tu.kind === "mbt" && friends.length <= 2 && centreState && centreState.owner === 1 - SIDE && !usInCentre) return false;
    const relief29Holds = !!(t.relief29 && enemyArmourInCentre === 0 && friends.some(f => f.id !== tu.id && f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 2));
    const arm34Holds = !!(t.arm34 && !centreEmergency && friends.filter(f => f.id !== tu.id && f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16).length >= enemyArmourInCentre);
    const swapHolds45 = !!(t.swapped45 && friends.filter(f => f.id !== tu.id && f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16).length >= enemyArmourInCentre);
    if (tu.kind === "mbt" && mbtCentreThreat && !(t.soleDispatch && !centreEmergency && enemyArmourInCentre === 0 && !armourClosingCentre) && !relief29Holds && !arm34Holds && !swapHolds45) return false;
    if (tu.kind === "mbt" && !mbtCentreThreat && !centreSafeForFlank && !t.soleDispatch && !relief29Holds && !arm34Holds && !swapHolds45) return false;
    if (tu.kind !== "mbt" && centreEmergency && centreEmptyDur < 300 && !(t.relief && centreDuty)) return false;
    if (t.partnerId != null && tob) { const p33 = aliveById(t.partnerId); if (p33 && dist(p33.x, p33.y, tob.x, tob.y) <= FP * 36) t.deadline = Math.max(t.deadline || 0, tickNow + 200); }
    if (tu && tob && tickNow < t.since + 2400) { const dd45 = dist(tu.x, tu.y, tob.x, tob.y); if (t.bestD45 == null || dd45 < t.bestD45 - FP * 2) { t.bestD45 = dd45; t.bestDT45 = tickNow; t.deadline = Math.max(t.deadline || 0, tickNow + 300); } }
    if (!t.arrivedAt && tickNow > (t.deadline || t.since + 700) && tob && dist(tu.x, tu.y, tob.x, tob.y) > tob.radius + FP * (tu.kind === "scout" ? 3 : 6)) {
      flankTaskFail = { unitId: t.unitId, idx: t.idx, until: tickNow + 400 }; return false;
    }
    return true;
  });
  const maxFlankTasks = Math.min(advForDispatch >= 2 ? 2 : 1, Math.max(1, friends.length - 1));
  const emergFlankDispatch = !centreSafeForFlank && centreEmergency && centreEmptyDur >= 300 && mbtSupportNearCentre;
  const reliefDur = reliefTradeRisk ? 60 : 150;
  const reliefFlankDispatch = !centreSafeForFlank && !emergFlankDispatch && usInCentre && !centreLeak && centreDutyInside && sustainedFlanks.some(f => f.dur >= reliefDur);
  const mbtRelief29 = !centreSafeForFlank && !emergFlankDispatch && !reliefFlankDispatch && enemyArmourInCentre === 0 && usInCentre && mbtPrimary && mbtSecondary && sustainedFlanks.some(f => f.dur >= 300);
  const susArmN32 = sustainedFlanks.map(f => flankArmourN(f.ob));
  const scout32Dispatch = !centreSafeForFlank && !emergFlankDispatch && usInCentre && enemyArmourInCentre === 0 && !centreEmergency && friends.length >= 3 && sustainedFlanks.some((f, i) => f.dur >= 150 && susArmN32[i] === 0);
  const usArmBand34 = friends.filter(f => f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16).length;
  const parkedArmCache34 = new Map();
  const parkedArmN34 = (ob) => { let v = parkedArmCache34.get(ob); if (v === undefined) { v = memList.filter(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, ob.x, ob.y) <= ob.radius + FP * 16 && (tickNow - m.last < 400 || (m.speed < 2500 && tickNow - m.last < 1200))).length; parkedArmCache34.set(ob, v); } return v; };
  const armourOnlySeen34 = seenEnemyKinds34.size > 0 && ![...seenEnemyKinds34].some(k => k === "scout" || k === "drone" || k === "apc" || k === "artillery");
  const arm34Eligible34 = (ob) => parkedArmN34(ob) === 1 || (parkedArmN34(ob) === 0 && armourOnlySeen34 && !holderOf(ob));
  const arm34Trigger34 = (f) => f.dur >= 150 || ((flankLeakCum34[f.idx] || 0) >= 200 && f.dur >= 30);
  const arm34Dispatch = !centreSafeForFlank && !emergFlankDispatch && usInCentre && !centreEmergency && advForDispatch >= 0 && usArmBand34 > enemyArmourInCentre && sustainedFlanks.some(f => arm34Trigger34(f) && arm34Eligible34(f.ob));
  const mbtAccounted40 = centre && memList.some(m => m.kind === "mbt") && !memList.some(m => m.kind === "mbt" && tickNow - m.last < 1200 && dist(m.x, m.y, centre.x, centre.y) > centre.radius + FP * 34);
  const apc40Trigger = (f) => f.dur >= 120 && (() => { const h = holderOf(f.ob); return (!!h && h.kind === "apc" && parkedArmN34(f.ob) === 1) || (!h && parkedArmN34(f.ob) === 0 && f.dur >= 200 && mbtAccounted40 && advForDispatch >= 1); })();
  const apc40Dispatch = !centreSafeForFlank && !emergFlankDispatch && usInCentre && !centreEmergency && advForDispatch >= 0 && usArmBand34 >= enemyArmourInCentre && friends.length >= 3 && sustainedFlanks.some(f => apc40Trigger(f));
  if (centreSafeForFlank || emergFlankDispatch || reliefFlankDispatch || mbtRelief29 || scout32Dispatch || arm34Dispatch || apc40Dispatch) {
    for (let wi32 = 0; wi32 < sustainedFlanks.length; wi32++) {
      const wf = sustainedFlanks[wi32];
      const fArmN31 = susArmN32[wi32];
      if (fArmN31 >= 3) continue;
      const reliefOnly = !centreSafeForFlank && !emergFlankDispatch;
      if (reliefOnly && wf.dur < reliefDur && !arm34Trigger34(wf) && !apc40Trigger(wf)) continue;
      const existing = flankTasks.filter(t => t.idx === wf.idx);
      if (existing.length >= 2) continue;
      if (existing.length === 0 && new Set(flankTasks.map(t => t.idx)).size >= maxFlankTasks) break;
      const tasked = new Set(flankTasks.map(t => t.unitId));
      const othersInside = (u) => friends.some(f => f.id !== u.id && insideCentre(f));
      const cands = [];
      const holdersViable = (cand) => {
        const left = friends.filter(f => f.id !== cand.id && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 16);
        return left.some(f => f.hp / f.maxHp >= 0.4);
      };
      if (mbtSecondary && !tasked.has(mbtSecondary.id) && mbtSecondary.hp / mbtSecondary.maxHp >= 0.3 && othersInside(mbtSecondary) && holdersViable(mbtSecondary)) cands.push(mbtSecondary);
      if (flankDuty && !tasked.has(flankDuty.id)) cands.push(flankDuty);
      for (const u of scouts) if (u !== centreDuty && u !== flankDuty && !tasked.has(u.id)) cands.push(u);
      if (centreDuty && !tasked.has(centreDuty.id) && friends.some(f => f.kind === "mbt" && insideCentre(f))) cands.push(centreDuty);
      const stayLoses = lead + netRate * remaining < 0;
      if (mbtPrimary && !tasked.has(mbtPrimary.id) && mbtPrimary.hp / mbtPrimary.maxHp >= 0.4 && ((othersInside(mbtPrimary) && holdersViable(mbtPrimary)) || (wideEnemyArmourNearCentre === 0 && usHeldCentreSince >= 0 && tickNow - usHeldCentreSince > 200 && advForDispatch >= 1 && (friends.length >= 2 || stayLoses)))) cands.push(mbtPrimary);
      const notBlacklisted = (u) => !(flankTaskFail && flankTaskFail.unitId === u.id && flankTaskFail.idx === wf.idx && tickNow < flankTaskFail.until);
      const softHolderNow = memList.some(m => tickNow - m.last < 300 && (m.kind === "scout" || m.kind === "drone" || m.kind === "apc") && dist(m.x, m.y, wf.ob.x, wf.ob.y) <= wf.ob.radius + FP * 4);
      const pushTask = (u, partnerId, r29, s32, a34, a40) => { const vc = reliefOnly && u.kind === "scout" && reliefTradeRisk && softHolderNow; flankTasks.push({ unitId: u.id, idx: wf.idx, since: tickNow, arrivedAt: 0, partnerId: partnerId != null ? partnerId : null, relief: reliefOnly, relief29: !!r29, scout32: !!s32, arm34: !!a34, apc40: !!a40, viaCentre: vc, soleDispatch: u.kind === "mbt" && !friends.some(f => f.id !== u.id && insideCentre(f)), deadline: tickNow + 400 + (vc ? 350 : 0) + Math.round(dist(u.x, u.y, wf.ob.x, wf.ob.y) / FP) * (u.kind === "scout" ? 6 : 12) });
        if (u.kind === "scout" && centre && enemyArmourInCentre >= 1 && !vc) {
          const dx = wf.ob.x - u.x, dy = wf.ob.y - u.y, L2 = dx * dx + dy * dy;
          const tt = L2 > 0 ? Math.max(0, Math.min(1, ((centre.x - u.x) * dx + (centre.y - u.y) * dy) / L2)) : 0;
          const px = u.x + dx * tt, py = u.y + dy * tt;
          if (dist(px, py, centre.x, centre.y) <= centre.radius + FP * 6) { const sV = st(u); sV.viaGoal = centre.stagePt; sV.lastVia = centre.stagePt; sV.viaD0 = dist(u.x, u.y, wf.ob.x, wf.ob.y); sV.path = null; sV.lastRepath = -999; }
        }
      };
      const pairViable = (mbtPick, scoutPick, addN) => {
        if (!mbtPick || !scoutPick) return false;
        if (flankTasks.length + (addN || 2) > friends.length - 1) return false;
        return friends.some(f => f.id !== mbtPick.id && f.id !== scoutPick.id && insideCentre(f) && f.hp / f.maxHp >= 0.4);
      };
      const holder = holderOf(wf.ob);
      const holderStrong = (!holder || holderIsArmour(holder)) && holderHpOf(holder) > 0.3;
      if (existing.length === 1) {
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
      const parkedArm31 = memList.filter(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, wf.ob.x, wf.ob.y) <= wf.ob.radius + FP * 16 && (tickNow - m.last < 400 || (m.speed < 2500 && tickNow - m.last < 1200)));
      const fArmN31p = parkedArm31.length;
      const fArmHp31p = parkedArm31.reduce((s, m) => s + m.hpFrac / FP, 0);
      if (fArmN31p === 2 && existing.length === 0 && (wf.rate >= 3 || wf.dur >= 600) && wf.dur >= 150 && (netRate <= 0 || lead + netRate * remaining < 0 || (wf.dur >= 600 && lead < 0 && netRate <= 2)) && enemyArmourInCentre === 0 && usInCentre && !centreLeak && !centreEmergency && (advForDispatch >= 1 || wf.dur >= 600) && mbtPrimary && mbtSecondary && !tasked.has(mbtSecondary.id) && mbtSecondary.hp / mbtSecondary.maxHp >= 0.4 && othersInside(mbtSecondary) && holdersViable(mbtSecondary) && notBlacklisted(mbtSecondary)) {
        const scout31 = cands.filter(u => u.kind === "scout" && notBlacklisted(u)).sort((a, b) => (b.hp / b.maxHp) - (a.hp / a.maxHp))[0];
        if (scout31 && pairViable(mbtSecondary, scout31) && fArmHp31p <= (mbtSecondary.hp / mbtSecondary.maxHp + scout31.hp / scout31.maxHp) * 1.25) {
          pushTask(mbtSecondary, scout31.id, true);
          pushTask(scout31, mbtSecondary.id);
          continue;
        }
      }
      if (arm34Eligible34(wf.ob) && existing.length === 0 && arm34Trigger34(wf) && usArmBand34 > enemyArmourInCentre && usInCentre && !centreEmergency && advForDispatch >= 0 && flankTasks.length + 1 <= friends.length - 1) {
        const pick34 = cands.filter(u => u.kind === "mbt" && notBlacklisted(u) && u.hp / u.maxHp >= 0.4 && othersInside(u) && holdersViable(u))
          .sort((a, b) => (b.hp / b.maxHp) - (a.hp / a.maxHp))[0];
        if (pick34) { pushTask(pick34, null, false, false, true); continue; }
      }
      if (!holderOf(wf.ob) && existing.length === 0 && wf.dur >= 600 && usInCentre && enemyArmourInCentre === 0 && !centreEmergency && !centreLeak && lead < 0 && mbtPrimary && mbtSecondary && !tasked.has(mbtSecondary.id) && mbtSecondary.hp / mbtSecondary.maxHp >= 0.6 && othersInside(mbtSecondary) && holdersViable(mbtSecondary) && notBlacklisted(mbtSecondary)) {
        const scout44 = cands.filter(u => u.kind === "scout" && notBlacklisted(u) && u.hp / u.maxHp >= 0.5).sort((x, y) => (y.hp / y.maxHp) - (x.hp / x.maxHp))[0];
        if (scout44 && pairViable(mbtSecondary, scout44)) { pushTask(mbtSecondary, scout44.id, true); pushTask(scout44, mbtSecondary.id); continue; }
      }
      if (apc40Trigger(wf) && existing.length === 0 && usInCentre && !centreEmergency && advForDispatch >= 0 && usArmBand34 >= enemyArmourInCentre && flankTasks.length + 1 <= friends.length - 1) {
        const mbtInsideViable40 = friends.some(f => (f.kind === "mbt" || f.kind === "apc") && insideCentre(f) && f.hp / f.maxHp >= 0.4);
        const pick40 = cands.filter(u => u.kind === "scout" && notBlacklisted(u) && u.hp / u.maxHp >= (holderOf(wf.ob) ? 0.5 : 0.9) && (u !== centreDuty || mbtInsideViable40))
          .sort((a, b) => dist(a.x, a.y, wf.ob.x, wf.ob.y) - dist(b.x, b.y, wf.ob.x, wf.ob.y))[0];
        if (pick40) { pushTask(pick40, null, false, false, false, true); continue; }
      }
      const knownSoft32 = !!holder && !holderIsArmour(holder);
      const soft32 = fArmN31 === 0 && parkedArmN34(wf.ob) === 0 && (!holder || knownSoft32) && (holder ? true : !armourOnlySeen34);
      if (soft32 && existing.length === 0 && wf.dur >= 150 && usInCentre && enemyArmourInCentre === 0 && !centreEmergency && !centreLeak && advForDispatch >= 0 && flankTasks.length + 1 <= friends.length - 1 && (knownSoft32 || friends.length >= 3)) {
        const mbtInsideViable32 = friends.some(f => (f.kind === "mbt" || f.kind === "apc") && insideCentre(f) && f.hp / f.maxHp >= 0.4);
        const scout32 = cands.filter(u => u.kind === "scout" && notBlacklisted(u) && u.hp / u.maxHp >= 0.5 && (u !== centreDuty || mbtInsideViable32))
          .sort((a, b) => dist(a.x, a.y, wf.ob.x, wf.ob.y) - dist(b.x, b.y, wf.ob.x, wf.ob.y))[0];
        const apc32 = !scout32 && mbtInsideViable32 ? friends.find(f => f.kind === "apc" && !tasked.has(f.id) && notBlacklisted(f)) : null;
        const pick32 = scout32 || apc32;
        if (pick32) { pushTask(pick32, null, false, true); continue; }
      }
      const pool = (emergFlankDispatch ? cands.filter(u => u.kind === "scout") : reliefOnly ? cands.filter(u => u.kind === "scout" && u !== centreDuty) : cands).filter(u => soloOkV22(u, wf)).filter(u => !(u.kind === "scout" && armourOnlySeen34 && !holder));
      const pick = fArmN31 >= 2 ? null : pool.find(notBlacklisted);
      if (pick) { pushTask(pick, null); continue; }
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
  const lastStand = centreOpen && friends.length <= 2;
  const centreHolders = centre ? memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 2) : [];
  const centreHolderN = centreHolders.length;
  const centreHolderHp = centreHolders.reduce((mx, m) => Math.max(mx, m.hpFrac / FP), 0);
  const emptyFlanks = objectives.map((ob, i) => i).filter(i => i !== centreIdx && !(objState[i] && objState[i].owner === 1 - SIDE && objState[i].state === "held") && !memList.some(m => tickNow - m.last < 200 && dist(m.x, m.y, objectives[i].x, objectives[i].y) <= objectives[i].radius + FP * 6));
  if (false && scoreFrozen && usInCentre && lead < 0 && enemyArmourInCentre === 0 && emptyFlanks.length && mbtPrimary && mbtSecondary && !flankTasks.some(t => t.unitId === mbtSecondary.id) && mbtSecondary.hp / mbtSecondary.maxHp >= 0.6 && insideCentre(mbtPrimary) && mbtPrimary.hp / mbtPrimary.maxHp >= 0.4) {
    const capIdx44 = emptyFlanks.slice().sort((x, y) => dist(mbtSecondary.x, mbtSecondary.y, objectives[x].x, objectives[x].y) - dist(mbtSecondary.x, mbtSecondary.y, objectives[y].x, objectives[y].y))[0];
    flankTasks.push({ unitId: mbtSecondary.id, idx: capIdx44, since: tickNow, arrivedAt: 0, partnerId: null, relief: false, relief29: false, scout32: false, arm34: true, apc40: false, viaCentre: false, soleDispatch: false, deadline: tickNow + 400 + Math.round(dist(mbtSecondary.x, mbtSecondary.y, objectives[capIdx44].x, objectives[capIdx44].y) / FP) * 12 });
  }
  const flankLeakUnknown34 = sustainedFlanks.some(f => !holderOf(f.ob));
  let parkedSquad41 = null;
  if (centre) for (const m of memList) {
    if (m.kind !== "mbt" && m.kind !== "apc") continue;
    if (tickNow - m.last > 400 || m.hpFrac < FP * 0.9 || m.speed >= 2500) continue;
    const dcS41 = dist(m.x, m.y, centre.x, centre.y);
    if (dcS41 <= centre.radius + FP * 3 || dcS41 > centre.radius + FP * 20) continue;
    if (!parkedSquad41 || m.hpFrac > parkedSquad41.hpFrac) parkedSquad41 = m;
  }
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
  const h0 = heightAt(stx, sty) + 6, h1 = heightAt(ttx, tty) + 3;
  const steps = Math.max(1, Math.floor(d / 32768));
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
  let finishArm43 = null;
  if (!o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc"))) {
    for (const m of ctx.memList) {
      if ((m.kind === "mbt" || m.kind === "apc") && !likelyDead45(m) && (m.hpFrac / FP) * (R.units[m.kind].hp || 100) <= 30 && tickNow - m.last < 250 && distT(u.x, u.y, m.x, m.y) <= 12) { finishArm43 = m; break; }
    }
  }
  if (finishArm43 && finishArm43.hpFrac === 0) s.finishLatch46 = { ...finishArm43 };
  else if (s.finishLatch46 && (o.contacts.some(c => c.id === s.finishLatch46.id) || tickNow - s.finishLatch46.last >= 200 || distT(u.x, u.y, s.finishLatch46.x, s.finishLatch46.y) > 20 || s.latchFired46 === s.finishLatch46.id)) s.finishLatch46 = null;
  if (finishArm43 && (!myTarget || myTarget.kind === "missile")) myTarget = finishArm43;
  else if (!finishArm43 && s.finishLatch46 && (!myTarget || myTarget.kind === "missile" || ((myTarget.kind === "mbt" || myTarget.kind === "apc") && (myTarget.hpFrac / FP) * ((R.units[myTarget.kind] && R.units[myTarget.kind].hp) || 100) > 30)) && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc")) && (smokeBlocks46(u.x, u.y, s.finishLatch46.x, s.finishLatch46.y, o.smokes) || !losClear44(u.x, u.y, s.finishLatch46.x, s.finishLatch46.y, 20))) myTarget = s.finishLatch46;
  if (!myTarget) {
    let bd = 42;
    for (const m of ctx.memList) {
      if (tickNow - m.last > 240) continue;
      if (likelyDead45(m)) continue;
      if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile" && m.kind !== "artillery") continue;
      const d = distT(u.x, u.y, m.x, m.y);
      if (d < bd) { bd = d; myTarget = m; }
    }
  }
  const aliveArm45 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && !likelyDead45(m) && tickNow - m.last < 600);
  const pairFocus45 = aliveArm45.length === 1 && ctx.otherMbtAlive && !o.contacts.some(c => c.kind === "missile") && !ctx.missileThreat && !(ctx.missileMem && tickNow - ctx.missileMem.last < 300) && (tickNow - aliveArm45[0].last < 300 || (centre && distT(aliveArm45[0].x, aliveArm45[0].y, centre.x, centre.y) <= centre.radius / FP + 24));
  if (pairFocus45) myTarget = o.contacts.find(c => c.id === aliveArm45[0].id) || aliveArm45[0];
  const ff48 = (ctx.flankFinish48 && ctx.flankFinish48.unitId === u.id && hpFrac >= 0.3 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && c.id !== ctx.flankFinish48.holder.id && distT(u.x, u.y, c.x, c.y) <= 22)) ? ctx.flankFinish48 : null;
  if (ff48) myTarget = o.contacts.find(c => c.id === ff48.holder.id) || ff48.holder;
  const nearFlank = nearFlankIdx >= 0 ? objectives[nearFlankIdx] : null;
  const primary = role === "primary";
  const primaryHurt = !ctx.mbtPrimary || ctx.mbtPrimary.hp / ctx.mbtPrimary.maxHp < 0.85;
  const centreSecure = ctx.centreState && ctx.centreState.owner === SIDE && ctx.centreState.state === "held" && ctx.enemyArmourNearCentre === 0 && ctx.wideEnemyArmourNearCentre === 0 && ctx.usHeldCentreSince >= 0 && tickNow - ctx.usHeldCentreSince > 150;
  const artyThreat = ctx.memList.some(m => m.kind === "artillery" && tickNow - m.last < 900) || tickNow - lastShellTick < 400;
  const flankMassNear = nearFlank ? ctx.memList.filter(m => tickNow - m.last < 400 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, nearFlank.x, nearFlank.y) <= nearFlank.radius + FP * 16).length : 0;
  let homeOb = primary ? centre : ((centreLeak || primaryHurt || ctx.enemyArmourNearCentre > 0 || artyThreat || !centreSecure || ctx.handover || flankMassNear >= 2) ? centre : (nearFlank || centre));
  const myFlankTask = (ctx.flankTasks || []).find(t => t.unitId === u.id) || null;
  if (myFlankTask) homeOb = objectives[myFlankTask.idx] || homeOb;
  if (ff48 && !myFlankTask) homeOb = ff48.ob;
  s.flankNav = (myFlankTask || (homeOb && homeOb !== centre)) ? 1 : 0;
  const pair31Partner = myFlankTask && myFlankTask.partnerId != null ? friends.find(f => f.id === myFlankTask.partnerId) : null;
  const pair31Sync = !!(pair31Partner && (ctx.flankTasks || []).some(t => t.unitId === pair31Partner.id && t.idx === myFlankTask.idx));
  const bal = armourBalance(u, ctx);
  let armourMemN36 = 0;
  for (const m of ctx.memList) if ((m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400) armourMemN36++;
  let armourMem40 = 0;
  for (const m of ctx.memList) if ((m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 1200) armourMem40++;
  const weakestArmour = !friends.some(f => (f.kind === "mbt" || f.kind === "apc") && f.id !== u.id && f.hp < u.hp);
  const disengage = ((bal.outnumbered && hpFrac < 0.8) || (bal.losing && hpFrac < 0.55 && weakestArmour)) && !desperate && !pair31Sync;
  const liveTgt0 = focus && focus.kind !== "drone" ? focus : null;
  const laneFriendBlocked = liveTgt0 && dist(u.x, u.y, liveTgt0.x, liveTgt0.y) <= spec.gun.maxRange && friendlyInLane(u, liveTgt0.x, liveTgt0.y, friends) && !lineBlocked(u.x, u.y, liveTgt0.x, liveTgt0.y);
  if (laneFriendBlocked) s.laneBlockN = Math.min(80, (s.laneBlockN || 0) + dt49);
  else s.laneBlockN = Math.max(0, (s.laneBlockN || 0) - 2 * dt49);
  const anyNear = o.contacts.some(c => distT(u.x, u.y, c.x, c.y) < 34);
  const soleInside = centre && dist(u.x, u.y, centre.x, centre.y) <= centre.radius && !friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius);
  const lead41 = o.score[SIDE] - o.score[1 - SIDE];
  const hpOf41 = (m) => (m.hpFrac / FP) * (R.units[m.kind].hp || 100);
  const presumedDead41 = (m) => (m.hpFrac <= FP * 0.16 && tickNow - m.last >= 250) || (m.hpFrac <= FP * 0.55 && tickNow - m.last >= 600);
  const presumedDeadConv45 = (m) => presumedDead41(m) || (m.hpFrac <= FP * 0.25 && tickNow - m.last >= 150 && centre && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 8 && friends.some(f => f.alive && !(R.units[f.kind] && R.units[f.kind].air) && distT(f.x, f.y, m.x, m.y) <= 6 && losClear44(f.x, f.y, m.x, m.y, (R.units[f.kind] && R.units[f.kind].sensor) || 20)));
  const seenArm41 = [...seen41.values()].filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 1500);
  const aliveArm41 = seenArm41.filter(m => !presumedDead41(m));
  const missileAlive41 = [...seen41.values()].some(m => m.kind === "missile" && tickNow - m.last < 900 && !(m.hpFrac <= FP * 0.16 && tickNow - m.last >= 250));
  const artyAlive41 = [...seen41.values()].some(m => m.kind === "artillery" && tickNow - m.last < 900);
  const engineer41 = [...seen41.values()].some(m => m.kind === "engineer" && tickNow - m.last < 600);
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
    if (dc41 <= centre.radius + FP * 3 || dc41 > centre.radius + FP * 20) continue;
    if (!parked41 || m.hpFrac > parked41.hpFrac) parked41 = m;
  }
  if (s.hunt41Id != null) {
    const cur41 = ctx.memList.find(m => m.id === s.hunt41Id);
    if (!cur41 || tickNow - cur41.last > 500 || cur41.hpFrac < FP * 0.35 || (hpFrac < 0.45 && cur41.hpFrac > FP * 0.8)) s.hunt41Id = null;
    else parked41 = cur41;
  }
  const designated41 = !partner41 || hpFrac > partner41.hp / partner41.maxHp || (hpFrac === partner41.hp / partner41.maxHp && !primary);
  const hunterGate41 = hpFrac >= (s.hunt41Id != null ? 0.3 : 0.55) && designated41;
  const huntRecall41 = !!(partner41 && partner41.hp / partner41.maxHp < 0.3 && partnerInside41 && ctx.enemyArmourNearCentre >= 2);
  const huntLane41 = parked41 && (distT(u.x, u.y, parked41.x, parked41.y) <= 22 || !lineBlocked(u.x, u.y, parked41.x, parked41.y));
  const huntRace44 = false;
  const hunt41 = !!(parked41 && !huntRace44 && !myFlankTask && !soleInside && hunterGate41 && huntLane41 && (partnerInside41 || scoutInside41) && (armourMem40 >= 3 || (aliveArm41.length >= 2 && lead41 > 800)) && !missileAlive41 && !engineer41 && !huntRecall41 && !(centreLeak && ctx.enemyArmourInCentre >= 1 && !partnerInside41));
  if (hunt41) s.hunt41Id = parked41.id;
  const converge41 = !!(loneArm41 && !myFlankTask && (myMbtHp41 >= hpOf41(loneArm41) * (friends.filter(f => f.kind === "mbt").length >= 2 ? 0.95 : 1.15) || (friends.filter(f => f.kind === "mbt").length >= 2 && myMbtHp41 >= hpOf41(loneArm41) * 0.7)) && hpFrac >= 0.2);
  let survive41 = !!(loneArmSurv41 && !converge41 && !myFlankTask && lead41 > 1200 && myMbtHp41 < hpOf41(loneArmSurv41) * 1.15);
  if (survive41) s.survive41On = 1;
  else if (s.survive41On && loneArmSurv41 && !converge41 && !myFlankTask && lead41 > 400 && myMbtHp41 < hpOf41(loneArmSurv41) * 1.15) survive41 = true;
  else s.survive41On = 0;
  const huntTgt41 = converge41 ? loneArm41 : (hunt41 ? parked41 : null);
  if (!myTarget && huntTgt41) myTarget = huntTgt41;
  const partnerAmmo49 = partner41 ? partner41.ammo : 99;
  if (u.ammo >= 0 && !soleInside && (u.ammo === 0 || (u.ammo <= 4 && partnerAmmo49 > 4 && !anyNear))) {
    const arrived = moveToward(u, spawnPt, FP * 1.5, order, {});
    if (arrived) order.throttle = 0;
    return;
  }
  let goal = null, arriveR = FP * 1.2, reverse = false, speedCap = 1;
  const artyMem = ctx.artyMemShared || null;
  const enemyArmourAlive = ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 600);
  const huntArty = hpFrac > 0.5 && !soleInside && !myFlankTask && !(centreLeak && !ctx.usInCentre) && (!primary || !enemyArmourAlive) && (artyMem || tickNow - lastShellTick < 400) && !(bal.eN >= 2 && !ctx.supportReady && ctx.supportETA > 70);
  if (huntArty) {
    if (artyMem) {
      moveToward(u, [artyMem.x, artyMem.y], FP * 10, order, {});
    } else if (centre) {
      const base = angleTo(centre.x, centre.y, enemySpawnPt[0], enemySpawnPt[1]);
      const a = base + Math.round(Math.sin(tickNow / 170) * 0.6 * FULL / (2 * Math.PI));
      const rad = (a / FULL) * 2 * Math.PI;
      moveToward(u, [centre.x + Math.cos(rad) * FP * 34, centre.y + Math.sin(rad) * FP * 34], FP * 6, order, {});
    }
  }
  const dHome = homeOb ? dist(u.x, u.y, homeOb.x, homeOb.y) : 0;
  const dTgt = myTarget ? distT(u.x, u.y, myTarget.x, myTarget.y) : 999;
  const tgtLive = !!(focus && focus.kind !== "drone" && myTarget === focus);
  if (!tgtLive && myTarget && dTgt <= (partner41 ? 8 : 12)) { if (!s.ncN43) s.ncHp43 = u.hp; s.ncN43 = (s.ncN43 || 0) + 1; } else if (tgtLive) s.ncN43 = 0;
  const ncBlindFire43 = !partner41 && (s.ncN43 || 0) >= 15 && u.hp <= (s.ncHp43 || u.hp) - 20;
  const tgtIsArmour = myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc" || myTarget.kind === "missile");
  const commitPhase = centreOpen || tickNow >= centreOpens - 20;
  const bearOff = (primary ? 0 : 0.55) + (s.bearRot || 0) * 0.6;
  const ptAt = (rMul, extra) => {
    const a = homeOb.edgeAng + Math.round(bearOff * FULL / (2 * Math.PI));
    const rad = (a / FULL) * 2 * Math.PI;
    const rr = homeOb.radius * rMul + (extra || 0);
    return [homeOb.x + Math.cos(rad) * rr, homeOb.y + Math.sin(rad) * rr];
  };
  let stagePtFor = homeOb ? ptAt(1, FP * 2.5) : null;
  if (homeOb && homeOb === centre && !commitPhase && (MAP.family === "city" || MAP.family === "bridge")) {
    if (!s.stagePt33 || s.stagePt33Home !== homeOb) { s.stagePt33 = stagePtFor; s.stagePt33Home = homeOb; }
    stagePtFor = s.stagePt33;
  } else if (commitPhase) { s.stagePt33 = null; s.stagePt33Home = null; }
  const edgePtFor = homeOb ? ptAt(0.65, 0) : null;
  if (homeOb) {
    const watchGoal = commitPhase ? edgePtFor : stagePtFor;
    const dWatch = dist(u.x, u.y, watchGoal[0], watchGoal[1]);
    if (dWatch > FP * 3) {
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
  const clearLaneRing35 = (tx, ty) => {
    const ck = Math.round(tx / FP) * 1000 + Math.round(ty / FP);
    if (s.ring35 && s.ring35.k === ck && tickNow - s.ring35.t < 30) return s.ring35.v;
    let best = null, bd = 1e9;
    const tryPt = (px, py) => {
      if (lineBlocked(px, py, tx, ty)) return;
      if (friendlyInLane({ id: u.id, x: px, y: py }, tx, ty, friends)) return;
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
  const stageGoalFor = () => {
    if (!(ctx.missileMem && tickNow - ctx.missileMem.last < 400)) return stagePtFor;
    if (s.stageGoalCache44 && tickNow - s.stageGoalCache44.t < 30) return s.stageGoalCache44.v;
    let best = null, bd = FP * 9;
    for (const [tx, ty] of coverTiles) {
      const c = tileCentre(tx, ty);
      if (dist(c[0], c[1], homeOb.x, homeOb.y) <= homeOb.radius + FP) continue;
      if (!losClear44(c[0], c[1], homeOb.x, homeOb.y, 20)) continue;
      const d = dist(c[0], c[1], stagePtFor[0], stagePtFor[1]);
      if (d < bd) { bd = d; best = c; }
    }
    s.stageGoalCache44 = { t: tickNow, v: best || stagePtFor };
    return s.stageGoalCache44.v;
  };
  const parkedMissile = ctx.memList.filter(m => m.kind === "missile" && tickNow - m.last < 1200).sort((a, b) => b.last - a.last)[0] || null;
  const blindDraftOk42 = ctx.draftOk44;
  const blindActive42 = !!(blindFire && blindDraftOk42 && tickNow - blindFire.tick < 700);
  let missileTgt = (ctx.missileMem && tickNow - ctx.missileMem.last < 200 ? ctx.missileMem : null) || ((droneThreat && !blindActive42 && !s.huntLatch47) ? null : parkedMissile);
  const primaryInside = ctx.mbtPrimary && centre && dist(ctx.mbtPrimary.x, ctx.mbtPrimary.y, centre.x, centre.y) <= centre.radius + FP;
  const partnerStaging44 = !!(ctx.mbtPrimary && centre && dist(ctx.mbtPrimary.x, ctx.mbtPrimary.y, centre.x, centre.y) <= centre.radius + FP * 16 && ctx.mbtPrimary.hp / ctx.mbtPrimary.maxHp >= 0.5);
  const armourFree = !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400);
  const soleMissileEnd43 = !!(centre && armourFree && lead41 > 0 && ctx.enemyArmourInCentre === 0 && !myFlankTask && !friends.some(f => f.id !== u.id && (f.kind === "mbt" || f.kind === "apc")) && !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "scout" || m.kind === "artillery") && tickNow - m.last < 600));
  const primaryBandEngaged = ctx.mbtPrimary && centre && dist(ctx.mbtPrimary.x, ctx.mbtPrimary.y, centre.x, centre.y) <= centre.radius + FP * 16 && !centreLeak;
  const missileIsCentreHolder = !!(missileTgt && centre && dist(missileTgt.x, missileTgt.y, centre.x, centre.y) <= centre.radius + FP * 4);
  const parkedOnly = missileTgt && tickNow - missileTgt.last >= 200 && !droneThreat;
  const missileLive27 = o.contacts.find(c => c.kind === "missile") || null;
  const huntMissile = ((!primary || (armourFree && missileIsCentreHolder)) && (ctx.supportReady || (primaryBandEngaged && parkedOnly) || (armourFree && missileIsCentreHolder)) && (primaryInside || partnerStaging44 || !centreLeak || missileIsCentreHolder) && missileTgt && distT(u.x, u.y, missileTgt.x, missileTgt.y) <= 38 && !(focus && focus.kind === "mbt" && focus.hpFrac < FP * 0.55 && !(missileLive27 && distT(u.x, u.y, missileLive27.x, missileLive27.y) <= 26)) && !(soleMissileEnd43 && !missileIsCentreHolder)) || (!ctx.otherMbtAlive && tickNow - strongSig44Tick < 700 && missileTgt && distT(u.x, u.y, missileTgt.x, missileTgt.y) <= 40 && (hpFrac >= 0.4 || missileLive27));
  const soleArmour27 = !friends.some(f => f.id !== u.id && (f.kind === "mbt" || f.kind === "apc"));
  const blindActive = blindActive42;
  const enemyArmourWeak27 = !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && m.hpFrac >= FP * 0.25);
  const threatPts42 = [...seen41.values()].filter(m => m.kind === "missile" && tickNow - m.last < 900 && !presumedDead41(m)).map(m => [m.x, m.y]);
  const accounted42 = seen41.size >= 4;
  const emergencyHunt = !!(primary && missileTgt && centre && !centreLeak && ctx.enemyArmourInCentre === 0 && enemyArmourWeak27 && !soleMissileEnd43 && threatPts42.length <= 1 && accounted42 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 32) && distT(u.x, u.y, missileTgt.x, missileTgt.y) <= 40 && (blindActive || (soleArmour27 && hpFrac < 0.65)));
  const armourThreat47 = [...seen41.values()].some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 900 && distT(u.x, u.y, m.x, m.y) <= 40 && m.hpFrac > FP * 0.35 && !presumedDead41(m));
  if (s.huntLatch47) {
    const lm47 = ctx.memList.find(m => m.id === s.huntLatch47 && m.kind === "missile");
    if (!lm47 || presumedDead41(lm47) || ctx.enemyArmourInCentre >= 1 || armourThreat47 || o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26) || (hpFrac < 0.22 && distT(u.x, u.y, lm47.x, lm47.y) > 20)) s.huntLatch47 = null;
    else if (!missileTgt) missileTgt = lm47;
  }
  if (!s.huntLatch47 && missileTgt && enemyArmourWeak27 && accounted42 && ctx.enemyArmourInCentre === 0 && !armourThreat47 && ((huntMissile || emergencyHunt) && (blindActive || soleArmour27) && (threatPts42.length <= 1 || soleArmour27) || (soleArmour27 && blindActive && hpFrac >= 0.3))) s.huntLatch47 = missileTgt.id;
  if (!s.huntLatch47 && missileTgt && soleArmour27 && blindHit47 && blindHit47.id === u.id && tickNow - blindHit47.tick < 900 && hpFrac >= 0.3 && ctx.enemyArmourInCentre === 0 && !armourThreat47) s.huntLatch47 = missileTgt.id;
  const blindSearch47 = !!(soleArmour27 && !missileTgt && !s.huntLatch47 && blindHit47 && blindHit47.id === u.id && tickNow - blindHit47.tick < 900 && ctx.enemyArmourInCentre === 0 && !armourThreat47 && hpFrac >= 0.3 && centre && !myFlankTask && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 30));
  const huntLatchOn47 = !!s.huntLatch47;
  const huntMissile27 = huntMissile || emergencyHunt || huntLatchOn47;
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
  const searchDraftOk42 = accounted42 || ([...seen41.values()].filter(m => m.kind === "drone").length >= 2 && ![...seen41.values()].some(m => m.kind === "mbt" || m.kind === "apc"));
  const iSearch = !!(searchPt && searchDraftOk42 && !myFlankTask && centre && !centreLeak && ctx.enemyArmourInCentre === 0 && enemyArmourWeak27 && !soleMissileEnd43 && hpFrac >= 0.6 && threatPts42.length <= 1 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26) && ((!primary && primaryInside) || (primary && (soleArmour27 || !ctx.otherMbtAlive))));
  const centreArmMem44 = centre ? ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6) : [];
  const primaryCover44 = !!(primaryInside || (ctx.mbtPrimary && centreArmMem44.some(m => distT(ctx.mbtPrimary.x, ctx.mbtPrimary.y, m.x, m.y) <= (centreArmMem44.length >= 2 ? 34 : 24))));
  const centreArmMem60044 = centre ? ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 600 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6) : false;
  const searchRole44 = (!primary && ctx.otherMbtAlive && primaryCover44) || (!ctx.otherMbtAlive && !centreArmMem60044);
  const screenedSearch44 = !!((searchPt || missileTgt) && (blindActive || ctx.missileMem || missileTgt) && (!missileTgt || distT(u.x, u.y, missileTgt.x, missileTgt.y) > 38) && searchRole44 && centre && hpFrac >= (missileTgt ? 0.45 : 0.55) && (!myFlankTask || tickNow - strongSig44Tick < 700) && !huntTgt41 && !survive41 && threatPts42.length <= 1 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 10));
  const staging44 = !!(primary && (tickNow - strongSig44Tick < 700 || (ctx.missileMem && tickNow - ctx.missileMem.last < 600)) && ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && centre && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6).length >= 2 && ctx.otherMbtAlive && !missileLive27 && !huntMissile && !enemyArmourWeak27 && (o.score[SIDE] - o.score[1 - SIDE]) > -200 && hpFrac >= 0.5 && centre && homeOb === centre && !myFlankTask && !huntTgt41 && !survive41);
  let lockBreakGoal44 = null;
  if (false && !ctx.otherMbtAlive && u.hp <= 66 && centre) {
    const mPos44 = missileLive27 || missileTgt || (ctx.missileMem && tickNow - ctx.missileMem.last < 400 ? ctx.missileMem : null);
    if (mPos44 && u.reload > ((mPos44.hpFrac <= FP * 0.5 && laneScreened44(u.x, u.y, mPos44.x, mPos44.y)) ? 20 : 12) && distT(u.x, u.y, mPos44.x, mPos44.y) <= 42) {
      if (s.lockBreak44 && tickNow - (s.lockBreakT44 || 0) < 20) lockBreakGoal44 = s.lockBreak44;
      else {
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
  const iRelieve = !!(false && blindActive && blindFire.id === u.id && hpFrac < 0.5 && ctx.otherMbtAlive && (ctx.supportETA <= 260 || ctx.fArmourNearCentre >= 2));
  const missileCovered42 = !!(missileTgt && ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && distT(missileTgt.x, missileTgt.y, m.x, m.y) <= 30));
  const bandFocus42 = !!(centre && blindActive && missileTgt && droneThreat && ctx.otherMbtAlive && (threatPts42.length >= 2 || !accounted42) && enemyArmourWeak27 && !centreLeak && ctx.enemyArmourInCentre === 0 && !myFlankTask && !huntTgt41 && !survive41 && (missileLive27 || friends.some(f => f.kind === "scout" || f.kind === "drone")) && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26));
  const blindFar42 = !!(centre && threatPt42 && !bandFocus42 && !myFlankTask && !huntTgt41 && !survive41 && !iSearch && !huntMissile27 && ctx.enemyArmourInCentre === 0 && dist(u.x, u.y, centre.x, centre.y) <= centre.radius + FP * 2 && distT(threatPt42[0], threatPt42[1], centre.x, centre.y) > 24 && (blindActive || (missileTgt && distT(missileTgt.x, missileTgt.y, centre.x, centre.y) > 28)) && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26));
  const droneMem42 = o.contacts.find(c => c.kind === "drone") || [...seen41.values()].filter(m => m.kind === "drone" && tickNow - m.last < 3000).sort((a, b) => b.last - a.last)[0] || null;
  const soleOrbit42 = !!(centre && soleArmour27 && !huntLatchOn47 && !myFlankTask && !huntTgt41 && !survive41 && ctx.enemyArmourInCentre === 0 && dist(u.x, u.y, centre.x, centre.y) <= centre.radius + FP * 2 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26) && (soleMissileEnd43 || (hpFrac < 0.5 && lead41 > 1500 && !threatPt42 && droneMem42 && [...seen41.values()].some(m => m.kind === "missile" && tickNow - m.last < 6000))));
  let kiteMissile48 = null;
  for (const m of seen41.values()) { if (m.kind === "missile" && tickNow - m.last < 900 && !presumedDead41(m) && (!kiteMissile48 || m.last > kiteMissile48.last)) kiteMissile48 = m; }
  const missileKite48 = !!(kiteMissile48 && !friends.some(f => f.kind === "scout") && !huntLatchOn47 && !myFlankTask && distT(u.x, u.y, kiteMissile48.x, kiteMissile48.y) < 48 && myMbtHp41 < 1.3 * Math.max(1, aliveArm41.filter(m => tickNow - m.last < 600).reduce((s2, m) => s2 + hpOf41(m), 0)));
    const retreat48 = !!(partner41 && partner41.alive && tickNow <= 1100 && hpFrac <= 0.3 && !huntTgt41 && o.contacts.filter(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 16).length >= 2 && distT(u.x, u.y, partner41.x, partner41.y) > 12 && distT(u.x, u.y, partner41.x, partner41.y) <= 32);
    if (retreat48 && tickNow - (s.smokeRetreatTick48 || -999) >= 10 && !(o.smokes || []).some(sm48 => distT(u.x, u.y, sm48.x, sm48.y) <= 8)) { order.ability = "smoke"; s.smokeRetreatTick48 = tickNow; }
    if (!retreat48) s.smokeRetreatTick48 = -999;
    const partnerHold48 = !!(partner41 && partner41.alive && tickNow <= 1100 && !retreat48 && partner41.hp / partner41.maxHp <= 0.3 && distT(u.x, u.y, partner41.x, partner41.y) > 8 && distT(u.x, u.y, partner41.x, partner41.y) <= 40 && ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && distT(partner41.x, partner41.y, m.x, m.y) <= 18).length >= 2);
  if (homeOb && !commitPhase) {
    if (ctx.enemyArmourNearCentre > 0 && ctx.supportETA > 100 && ctx.otherMbtAlive && dHome > homeOb.radius) { if (!s.commitWaitSince) { s.commitWaitSince = tickNow; s.commitWaitHp = u.hp; s.commitWaitX = u.x; s.commitWaitY = u.y; s.commitWaitPartnerD = partner41 && centre ? dist(partner41.x, partner41.y, centre.x, centre.y) : undefined; } } else if (tickNow < centreOpens - 100) s.commitWaitSince = 0;
    if (retreat48) {
      const ra48 = Math.atan2(u.y - partner41.y, u.x - partner41.x);
      goal = [partner41.x + Math.cos(ra48) * FP * 6, partner41.y + Math.sin(ra48) * FP * 6];
      arriveR = FP * 1.5; reverse = true;
    } else if (partnerHold48) {
      const paH48 = Math.atan2(u.y - partner41.y, u.x - partner41.x);
      goal = [partner41.x + Math.cos(paH48) * FP * 8, partner41.y + Math.sin(paH48) * FP * 8];
      arriveR = FP * 2; speedCap = 0.5;
    } else if (false && partner41 && partner41.alive && tickNow < 1400 && bal.eN >= 2 && myTarget && tgtIsArmour && distT(u.x, u.y, partner41.x, partner41.y) > 12 && distT(partner41.x, partner41.y, centre.x, centre.y) < distT(u.x, u.y, centre.x, centre.y) + 14 && !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && distT(partner41.x, partner41.y, m.x, m.y) <= 24)) {
      const eDC49b = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && centre).reduce((mn, m) => Math.min(mn, distT(m.x, m.y, centre.x, centre.y)), 999);
      goal = ptAt(1, FP * Math.min(34, Math.max(14, (eDC49b >= 999 ? 0 : eDC49b) + 26)));
      arriveR = FP * 1.5;
      if (dTgt < 26) reverse = true;
    } else if (staging44) {
      goal = rallyPt; arriveR = FP * 1.5;
    } else if (screenedSearch44) {
      goal = searchGoalNow44; arriveR = FP * 4; speedCap = 0.5;
    } else if (myTarget && !tgtIsArmour && dTgt <= 30 && primary) {
      goal = dTgt > 24 ? [myTarget.x, myTarget.y] : stageGoalFor();
      arriveR = FP * 1.5;
    } else {
      goal = stageGoalFor(); arriveR = FP * 1.5;
      const eDC49 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 300 && centre).reduce((mn, m) => Math.min(mn, distT(m.x, m.y, centre.x, centre.y)), 999);
      const rallyX49 = 14;
      if (myTarget && dTgt <= 30 && ((bal.eN >= 2 && (ctx.supportETA > 150 || missileThreat)) || (hpFrac < 0.85 && bal.eN <= 1 && !droneThreat))) { goal = ptAt(1, FP * rallyX49); if (dTgt < 24 && true) reverse = true; }
      const parkedIn34 = ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && m.speed < 2500 && centre && dist(m.x, m.y, centre.x, centre.y) <= centre.radius).length;
      const nearIn34 = ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && centre && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 14).length;
      if (((parkedIn34 >= 2) || (parkedIn34 >= 1 && nearIn34 >= 2)) && ctx.fArmourNearCentre >= 2 && tickNow >= centreOpens - 100) { goal = stageGoalFor(); arriveR = FP * 1.5; reverse = false; }
      if (false) { goal = ptAt(1, FP * 14); reverse = true; }
      if (myTarget && tgtIsArmour && dTgt < 13) reverse = true;
      if (myTarget && tgtIsArmour && dTgt <= 34 && lineBlocked(u.x, u.y, myTarget.x, myTarget.y)) {
        const ct = clearLaneTile(myTarget.x, myTarget.y, true);
        if (ct) { goal = ct; arriveR = FP * 1.2; }
      }
    }
  } else if (homeOb) {
    const fireTile = homeOb.fireTiles[0] || edgePtFor;
    const laneBlockedNow = myTarget && lineBlocked(u.x, u.y, myTarget.x, myTarget.y);
    const hopBand37 = dHome > homeOb.radius + FP * 2;
    const hop36Pt = (myTarget && laneBlockedNow && (s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && centreOpen && dTgt <= 16 && ((bal.eN <= 1 && armourMemN36 <= 1) || hopBand37 || (s.laneBlk35 || 0) >= 65)) ? localHop36(myTarget.x, myTarget.y) : null;
    const floorHold = soleInside && homeOb === centre;
    const tgtFarFromCentre = !!(myTarget && centre && dist(myTarget.x, myTarget.y, centre.x, centre.y) > centre.radius + FP * 10);
    const floorChaseBlocked = floorHold && tgtFarFromCentre;
    let weakHolder = null;
    if (centre && centreLeak) {
      for (const m of ctx.memList) {
        if (tickNow - m.last > 40) continue;
        if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile") continue;
        if (dist(m.x, m.y, centre.x, centre.y) > centre.radius + FP) continue;
        if (m.hpFrac < FP * 0.38 && (!weakHolder || m.hpFrac < weakHolder.hpFrac)) weakHolder = m;
      }
    }
    const enemyArmourThreat = ctx.enemyArmourNearCentre > 0 || (myTarget && tgtIsArmour && dTgt <= 34);
    const leakEmergency = !!(centreLeak && !ctx.usInCentre && homeOb === centre && ((centreHeldSince >= 0 && tickNow - centreHeldSince > 60) || !ctx.centreDuty));
    let commitThreatN = 0;
    if (centre) for (const m of ctx.memList) {
      if (tickNow - m.last > 320) continue;
      if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile") continue;
      if (dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 34) commitThreatN++;
    }
    const leakEmergencyCommit = leakEmergency && (commitThreatN <= 1 || !ctx.centreDuty || ctx.supportETA <= 260 || ctx.centreEmptyDur > 400);
    const syncEta = commitThreatN >= 2 ? 100 : 170;
    const lag45 = (partner41 && centre && ctx.otherMbtAlive) ? (distT(partner41.x, partner41.y, centre.x, centre.y) - distT(u.x, u.y, centre.x, centre.y)) : 0;
    const lagBlock45 = lag45 > 8 && commitThreatN >= 2 && dHome > homeOb.radius + FP * 10 && !(s.commitWaitSince && tickNow - s.commitWaitSince > 240);
    if (enemyArmourThreat && (ctx.supportETA > syncEta || lagBlock45) && ctx.otherMbtAlive && dHome > homeOb.radius) { if (!s.commitWaitSince) { s.commitWaitSince = tickNow; s.commitWaitHp = u.hp; s.commitWaitX = u.x; s.commitWaitY = u.y; s.commitWaitPartnerD = partner41 && centre ? dist(partner41.x, partner41.y, centre.x, centre.y) : undefined; } } else if (dHome <= homeOb.radius || (ctx.supportETA <= 70 && !lagBlock45) || !ctx.otherMbtAlive) s.commitWaitSince = 0;
    const stallBreak = !!(ctx.centreVacant && !centreLeak && ctx.enemyArmourInCentre === 0 && ctx.fArmourNearCentre >= 2 && ctx.supportETA > 150 && s.commitWaitSince && tickNow - s.commitWaitSince > 45 && friends.some(f => (f.kind === "mbt" || f.kind === "apc") && f.hp / f.maxHp < 0.95));
    const enemyMbtInCentre28 = centre ? ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && m.speed < 2500 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius).length : 0;
    const enemyMbtInCentre34 = centre ? ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP).length : 0;
    const pairedWait29 = enemyMbtInCentre28 >= 3 ? 20 : 60;
    const parkedPair30 = ctx.parkedPair30;
    const pairedEntryBreak = !!(commitThreatN >= 2 && (enemyMbtInCentre28 >= 2 || enemyMbtInCentre34 >= 2 || parkedPair30) && ctx.fArmourNearCentre >= 2 && s.commitWaitSince && tickNow - s.commitWaitSince > pairedWait29 && tickNow < centreOpens + 400);
    let bandArmour37 = 0, missileRing37 = false;
    if (centre) for (const m of ctx.memList) {
      if (tickNow - m.last >= 200) continue;
      const d37 = dist(m.x, m.y, centre.x, centre.y);
      if ((m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && d37 <= centre.radius + FP * 16) bandArmour37++;
      if (m.kind === "missile" && d37 <= centre.radius + FP * 34) missileRing37 = true;
    }
    const splitEntry37 = !!(commitThreatN >= 2 && enemyMbtInCentre34 === 1 && bandArmour37 === 1 && !missileRing37 && ctx.fArmourNearCentre >= 2 && s.commitWaitSince && tickNow - s.commitWaitSince > 45 && tickNow < centreOpens + 600);
    const fMbtInside37 = !!(centre && friends.some(f => f.id !== u.id && f.kind === "mbt" && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP));
    const partnerWait37 = friends.some(f => f.id !== u.id && f.kind === "mbt" && (unitState.get(f.id)?.commitWaitSince || 0) > 0);
    const pEB51 = pairedEntryBreak && (partnerWait37 || partnerInside41);
    const join40 = !!(centre && dHome > centre.radius && dHome <= centre.radius + FP * 16 && hpFrac >= 0.7 && (commitThreatN >= 2 || armourMem40 >= 3) && ctx.enemyArmourInCentre <= 2 && !ctx.memList.some(m => (m.kind === "missile" || m.kind === "engineer") && tickNow - m.last < 400) && !ctx.memList.some(m => m.kind === "apc" && tickNow - m.last < 400 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 16) && friends.some(f => f.id !== u.id && f.kind === "mbt" && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 4 && f.hp / f.maxHp < 0.95));
    const fireBreak30 = !!(dHome > homeOb.radius + FP * 8 && s.commitWaitSince && tickNow - s.commitWaitSince > 100 && s.commitWaitHp !== undefined && u.hp <= s.commitWaitHp - 30 && ctx.supportETA > 160 && ctx.supportETA <= 300 && (ctx.missileThreat || (ctx.missileMem && tickNow - ctx.missileMem.last < 200)) && s.commitWaitX !== undefined && (u.x - s.commitWaitX) * (u.x - s.commitWaitX) + (u.y - s.commitWaitY) * (u.y - s.commitWaitY) < (FP * 4) * (FP * 4));
    const partnerClosing44 = !!(partner41 && centre && s.commitWaitPartnerD !== undefined && dist(partner41.x, partner41.y, centre.x, centre.y) < s.commitWaitPartnerD - FP * 4);
    const commitBlocked = enemyArmourThreat && (ctx.supportETA > syncEta || lagBlock45) && ctx.otherMbtAlive && !leakEmergencyCommit && !ctx.scoreFrozen && dHome > homeOb.radius && !stallBreak && !pEB51 && !splitEntry37 && !fireBreak30 && !pair31Sync && !(s.commitWaitSince && tickNow - s.commitWaitSince > 120 && (commitThreatN <= 1 || ctx.supportETA <= 160 || !ctx.centreDuty || ctx.centreEmptyDur > 400) && (partnerClosing44 || tickNow - s.commitWaitSince > 240 || ctx.supportETA <= 160 || ctx.centreEmptyDur > 400));
    const rallyPt = ptAt(1, FP * 14);
    const crippled = hpFrac < 0.25 && bal.eN >= 1 && !desperate;
    const soleArmour = !friends.some(f => f.id !== u.id && (f.kind === "mbt" || f.kind === "apc"));
    let holderWeak = false;
    if (centre) for (const m of ctx.memList) {
      if (tickNow - m.last > 200) continue;
      if (m.kind !== "mbt" && m.kind !== "apc" && m.kind !== "missile") continue;
      if (dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP && m.hpFrac < FP * 0.6) holderWeak = true;
    }
    const myLead = o.score[SIDE] - o.score[1 - SIDE];
    const kite50arm = !ctx.otherMbtAlive && hpFrac < 0.4 && myLead > 250 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && !desperate && (aliveArm45.length >= 2 || (aliveArm45.length === 1 && hpOf41(aliveArm45[0]) > u.hp * 1.2));
    if (kite50arm) s.kite50 = tickNow;
    const kite50 = !!s.kite50 && !ctx.otherMbtAlive && myLead > 0 && aliveArm45.length >= 1 && hpFrac < 0.55 && !desperate;
    if (s.kite50 && (ctx.otherMbtAlive || aliveArm45.length === 0 || myLead <= 0)) s.kite50 = 0;
    const crippledContest = crippled && soleArmour && centreLeak && homeOb === centre && (bal.eN <= 1 || holderWeak || friends.some(f => f.kind === "scout") || myLead < 0);
    const scoutContest39 = !!(centre && ctx.enemyArmourInCentre >= 1 && myLead < 0 && friends.some(f => f.kind === "scout" && dist(f.x, f.y, centre.x, centre.y) <= centre.radius));
    const crippledBand = crippled && soleArmour && (centreLeak || scoutContest39) && homeOb === centre && !crippledContest && !kite50;
    const pairPreserve43 = hpFrac < 0.3 && partner41 && partner41.hp / partner41.maxHp > 0.5 && distT(u.x, u.y, partner41.x, partner41.y) <= 30 && partnerInside41 && homeOb === centre && myLead >= -200 && !huntTgt41 && !survive41 && !engineer41 && !missileThreat && !ctx.missileMem && myTarget && clearLaneTile(myTarget.x, myTarget.y, true);
    const regroup = (((bal.eN >= 2 && ctx.supportETA > 150 && hpFrac > 0.35 && !(soleInside && centreLeak && hpFrac >= 0.3)) || crippled) && !(partner41 && partner41.hp / partner41.maxHp < 0.3 && hpFrac >= 0.85) && !(hpFrac < 0.25 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && hpOf41(myTarget) <= 40 && dTgt <= 16) && !(crippled && bal.eN <= 1 && dHome <= homeOb.radius * FP + 4 * FP && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc"))) && !crippledContest && !crippledBand && !(leakEmergencyCommit && ctx.centreEmptyDur > 150) && !stallBreak && !pEB51 && !splitEntry37 && !fireBreak30 && !join40 && !pair31Sync && !iSearch && !screenedSearch44 && !iRelieve && !emergencyHunt && !huntTgt41 && !survive41 && !kite50;
    const partnerFront51 = !!(partner41 && myTarget && distT(partner41.x, partner41.y, myTarget.x, myTarget.y) < dTgt - 4);
    if (ctx.otherMbtAlive && bal.eN >= 2 && bal.outnumbered && ctx.supportETA > 110 && hpFrac < 0.8 && hpFrac > 0.18 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt <= 20 && homeOb === centre && !desperate && !partnerFront51) s.focus51 = tickNow;
    const focus51 = !!s.focus51 && ctx.otherMbtAlive && ctx.supportETA > 100 && hpFrac < 0.85 && hpFrac > 0.25 && !desperate && !(partner41 && distT(u.x, u.y, partner41.x, partner41.y) <= 12);
    if (s.focus51 && (!ctx.otherMbtAlive || ctx.supportETA <= 100 || hpFrac >= 0.85 || hpFrac <= 0.25)) s.focus51 = 0;
    const orbit51arm = !ctx.otherMbtAlive && !kite50 && myLead < -400 && hpFrac < 0.65 && hpFrac > 0.15 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && hpOf41(myTarget) > u.hp * 1.25 && bal.eN >= 1 && !desperate && homeOb === centre;
    if (orbit51arm) s.orbit51 = tickNow;
    const orbit51 = !!s.orbit51 && !ctx.otherMbtAlive && !kite50 && myLead < -100 && hpFrac < 0.75 && hpFrac > 0.12 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && !desperate;
    if (s.orbit51 && (ctx.otherMbtAlive || myLead >= -100 || hpFrac >= 0.75 || hpFrac <= 0.12 || !myTarget)) s.orbit51 = 0;
    const edgeEnter = centreLeak && !ctx.usInCentre && homeOb === centre && dHome <= homeOb.radius + FP * 3.5 && ctx.enemyArmourInCentre >= 1 && (bal.eN <= 1 || holderWeak);
    let hopGoal48 = null, hopArrive48 = FP * 1;
    if (partner41 && partner41.alive && !ctx.missileThreat && !huntMissile27 && !emergencyHunt && (s.laneStall48 || 0) >= 35 && (hpFrac >= 0.5 || partner41.reload > 30) && (tickNow > 1100 || partner41.hp / partner41.maxHp <= 0.5)) {
      const nearArm48 = o.contacts.filter(c => c.kind === "mbt" || c.kind === "apc").sort((x, y) => distT(u.x, u.y, x.x, x.y) - distT(u.x, u.y, y.x, y.y))[0];
      if (nearArm48 && distT(u.x, u.y, nearArm48.x, nearArm48.y) <= 16) {
        const partnerTrading48 = (distT(partner41.x, partner41.y, nearArm48.x, nearArm48.y) <= 14 || partner41.reload > 30) && (partnerInside41 || distT(partner41.x, partner41.y, nearArm48.x, nearArm48.y) <= 14);
        let armMemN48b = 0; for (const m of ctx.memList) { if ((m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 600) armMemN48b++; }
        const partnerOut48 = (o.contacts.filter(c => (c.kind === "mbt" || c.kind === "apc") && distT(partner41.x, partner41.y, c.x, c.y) <= 20).length >= 2 && armMemN48b >= 3) || (partner41.hpFrac / FP) <= 0.35;
        if (!partnerTrading48 || !partnerOut48) {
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
        }
      }
      if ((s.laneStall48 || 0) >= 110) s.laneStall48 = 0;
    }
    if (myFlankTask) {
      const flkEscOk34 = tickNow - (s.flkEsc34 || -999) > 250;
      if (dHome > homeOb.radius && s.path && s.pi < s.path.length) {
        if (s.flkPi34 !== s.pi) { s.flkPi34 = s.pi; s.flkPiSince34 = tickNow; }
        else if (tickNow - (s.flkPiSince34 || 0) > 60) {
          s.pi++; s.flkPi34 = s.pi; s.flkPiSince34 = tickNow;
          if (s.pi >= s.path.length) { if (flkEscOk34) { s.navEscalate = 1; s.escMinNext = 0; s.flkEsc34 = tickNow; } s.path = null; s.lastRepath = -999; }
        }
      } else { s.flkPi34 = -1; s.flkPiSince34 = tickNow; }
      if (dHome > homeOb.radius) {
        if (!s.flkPos34 || dist(u.x, u.y, s.flkPos34[0], s.flkPos34[1]) > FP * 2) { s.flkPos34 = [u.x, u.y]; s.flkPosSince34 = tickNow; }
        else if (tickNow - (s.flkPosSince34 || 0) > 75) { if (flkEscOk34) { s.navEscalate = 1; s.escMinNext = 0; s.flkEsc34 = tickNow; } s.path = null; s.lastRepath = -999; s.flkPos34 = [u.x, u.y]; s.flkPosSince34 = tickNow; }
      } else { s.flkPos34 = null; s.flkPosSince34 = tickNow; }
      const holderMem = ctx.memList.find(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 240 && dist(m.x, m.y, homeOb.x, homeOb.y) <= homeOb.radius + FP * 4);
      if (bal.eN >= 2 && hpFrac < 0.5 && dHome <= homeOb.radius) {
        goal = occupierGoal(u, homeOb, true, 0.55, 0.92); arriveR = FP * 0.4;
      } else if (bal.eN >= 2 && hpFrac < 0.5) {
        goal = [homeOb.x, homeOb.y]; arriveR = FP * 1.2;
      } else if (pair31Sync && dHome > homeOb.radius) {
        if ((s.partialN || 0) >= 1) { s.navEscalate = 1; s.escMinNext = 0; }
        goal = [homeOb.x, homeOb.y]; arriveR = FP * 0.5;
      } else if (dHome <= homeOb.radius * 0.7 && holderMem) {
        goal = occupierGoal(u, homeOb, true, 0.55); arriveR = FP * 0.4;
      } else if (myTarget && laneBlockedNow && dTgt <= 30 && dist(myTarget.x, myTarget.y, homeOb.x, homeOb.y) <= homeOb.radius + FP * (myFlankTask.arm34 ? 12 : 8)) {
        goal = [myTarget.x, myTarget.y]; arriveR = FP * 3.5;
      } else {
        goal = [homeOb.x, homeOb.y]; arriveR = FP * 0.5;
      }
    } else if (ctx.lastStand && ctx.centreLeak && homeOb === centre && !ctx.otherMbtAlive && (ctx.emptyFlanks || []).length && ((ctx.centreHolderN >= 2 && ctx.centreHolderHp >= 0.55 && hpFrac < 0.35) || (o.score[SIDE] - o.score[1 - SIDE] > 2 * Math.max(0, R.maxTicks - tickNow) + 200 && ctx.centreHolderN >= 1))) {
      const ef = ctx.emptyFlanks.map(i => objectives[i]).sort((a, b) => distT(u.x, u.y, a.x, a.y) - distT(u.x, u.y, b.x, b.y))[0];
      goal = occupierGoal(u, ef, true, primary ? 0 : 0.55, 0.85); arriveR = FP * 0.4;
    } else if (homeOb === centre && centre && ctx.centreState && ctx.centreState.owner !== SIDE && (ctx.centreState.state === "held" || ctx.centreState.state === "contested") && dHome <= centre.radius + FP * 3.5 && tickNow - lastCentreContact > 240 && (hpFrac >= 0.35 || myLead < 0)) {
      if (dHome > FP * 0.5) {
        const rr = centre.radius * 0.85;
        goal = [centre.x + (centre.x - u.x) / dHome * rr, centre.y + (centre.y - u.y) / dHome * rr]; arriveR = FP * 0.8;
      } else { goal = ptAt(1, centre.radius * 0.85); arriveR = FP * 0.8; }
    } else if (staging44) {
      goal = rallyPt; arriveR = FP * 2;
    } else if (screenedSearch44) {
      goal = searchGoalNow44; arriveR = FP * 4; speedCap = 0.5;
      const nearU44 = Math.min(...friends.filter(f => f.id !== u.id).map(f => distT(u.x, u.y, f.x, f.y)), ...o.contacts.map(c => distT(u.x, u.y, c.x, c.y)), 99);
      if (nearU44 < 2.5 && Math.abs(angDiff(u.heading, angleTo(u.x, u.y, goal[0], goal[1]))) > 700) reverse = true;
    } else if (false && !ctx.otherMbtAlive && centre && homeOb === centre && (o.score[SIDE] - o.score[1 - SIDE]) > -300 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && u.hp < (myTarget.hpFrac / FP) * (R.units[myTarget.kind].hp || 100) * 0.75 && dist(myTarget.x, myTarget.y, centre.x, centre.y) <= centre.radius + FP * 4) {
      let sh44 = null, shBd44 = 1e9;
      const robustShadow44 = (cx44, cy44) => !losClear44(myTarget.x, myTarget.y, cx44, cy44, 20) && !losClear44(myTarget.x + FP * 4, myTarget.y, cx44, cy44, 20) && !losClear44(myTarget.x - FP * 4, myTarget.y, cx44, cy44, 20) && !losClear44(myTarget.x, myTarget.y + FP * 4, cx44, cy44, 20) && !losClear44(myTarget.x, myTarget.y - FP * 4, cx44, cy44, 20);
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
      let pbGoal44 = null, pbBd44 = 1e9;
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
      const wedgeFriend44 = (s.pbStall44 || 0) >= 80 ? friends.filter(f => f.id !== u.id && f.alive && !(R.units[f.kind] && R.units[f.kind].air)).sort((x, y) => distT(u.x, u.y, x.x, x.y) - distT(u.x, u.y, y.x, y.y))[0] : null;
      if (pbGoal44 && laneVeto46) { goal = pbGoal44; arriveR = FP * 1; }
      else if (wedgeFriend44 && distT(u.x, u.y, wedgeFriend44.x, wedgeFriend44.y) < 4) {
        const wa44 = Math.atan2(u.y - wedgeFriend44.y, u.x - wedgeFriend44.x);
        goal = [u.x + Math.cos(wa44) * FP * 6, u.y + Math.sin(wa44) * FP * 6]; arriveR = FP * 1.5;
      }
      else if (pbGoal44) { goal = pbGoal44; arriveR = FP * 1; }
      else {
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
      if ((s.pbStall44 || 0) >= 110) s.pbStall44 = 0;
    } else if (weakHolder && hpFrac > 0.45 && homeOb === centre && !join40) {
      goal = [weakHolder.x, weakHolder.y]; arriveR = FP * 3;
    } else if (crippledContest) {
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
      goal = lockBreakGoal44; arriveR = FP * 1.5;
    } else if (huntTgt41) {
      s.flankNav = 1;
      const dH41 = distT(u.x, u.y, huntTgt41.x, huntTgt41.y);
      if (converge41 || huntTgt41.hpFrac < FP * 0.55) {
        if (!tgtLive && ncBlindFire43) {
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
        goal = [huntTgt41.x, huntTgt41.y]; arriveR = FP * 1.2;
      } else {
        const towardC41 = angleTo(huntTgt41.x, huntTgt41.y, centre.x, centre.y);
        const radH41 = (towardC41 / FULL) * 2 * Math.PI;
        goal = [huntTgt41.x + Math.cos(radH41) * FP * 16, huntTgt41.y + Math.sin(radH41) * FP * 16]; arriveR = FP * 2;
        if (dH41 <= 20 && !lineBlocked(u.x, u.y, huntTgt41.x, huntTgt41.y)) speedCap = 0.3;
      }
      if (distT(u.x, u.y, huntTgt41.x, huntTgt41.y) > 6) {
        if (!s.hunt41Pos || dist(u.x, u.y, s.hunt41Pos[0], s.hunt41Pos[1]) > FP * 2) { s.hunt41Pos = [u.x, u.y]; s.hunt41Since = tickNow; }
        else if (tickNow - (s.hunt41Since || 0) > 60) { s.navEscalate = 1; s.escMinNext = 0; if (s.path && s.pi < s.path.length - 1) s.pi++; s.path = null; s.lastRepath = -999; s.hunt41Pos = [u.x, u.y]; s.hunt41Since = tickNow; }
      }
    } else if (survive41) {
      s.flankNav = 1;
      const e41 = loneArm41;
      const flanks41 = objectives.map((ob, i) => i).filter(i => i !== centreIdx).map(i => objectives[i]).sort((a, b) => dist(b.x, b.y, e41.x, e41.y) - dist(a.x, a.y, e41.x, e41.y));
      let myOb41 = centre;
      if (flanks41.length) myOb41 = !partner41 ? flanks41[0] : (primary ? flanks41[0] : (flanks41[1] || flanks41[0]));
      const dE41 = distT(u.x, u.y, e41.x, e41.y);
      if (!partner41 && flanks41.length) {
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
          const eAng42 = Math.atan2(e41.y - centre.y, e41.x - centre.x);
          const gAng42 = eAng42 + (dE41 < 16 ? Math.PI : 2.2);
          goal = [centre.x + Math.cos(gAng42) * centre.radius * 0.85, centre.y + Math.sin(gAng42) * centre.radius * 0.85]; arriveR = FP * 1.2;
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
      const orbRef43 = droneMem42 || (threatPt42 ? { x: threatPt42[0], y: threatPt42[1] } : null);
      const oAng42 = (orbRef43 ? Math.atan2(orbRef43.y - centre.y, orbRef43.x - centre.x) : 0) + Math.PI + tickNow * 0.034;
      goal = [centre.x + Math.cos(oAng42) * centre.radius * 0.85, centre.y + Math.sin(oAng42) * centre.radius * 0.85]; arriveR = FP * 1.2;
    } else if (blindFar42) {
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
      if (myTarget && laneBlockedNow && dTgt <= 30) {
        const ct43 = clearLaneTile(myTarget.x, myTarget.y, true);
        goal = ct43 || ptAt(1, FP * 10); arriveR = FP * 1.2;
      } else { goal = ptAt(1, FP * 10); arriveR = FP * 1.5; }
      if (myTarget && dTgt <= 30) speedCap = 0.25;
      if (myTarget && dTgt < 24 && partner41 && partner41.hp / partner41.maxHp < 0.75) reverse = true;
    } else if (crippledBand) {
      if (myTarget && laneBlockedNow && dTgt <= 30) {
        const ct = (((myTarget.kind === "mbt" || myTarget.kind === "apc") && bal.eN <= 1 && !ctx.missileMem && !ctx.missileThreat && hpFrac < 0.35 && myLead < 0) ? clearLaneRing35(myTarget.x, myTarget.y) : null) || clearLaneTile(myTarget.x, myTarget.y, true);
        goal = ct || ptAt(1, FP * 3); arriveR = FP * 1.2;
      } else { goal = ptAt(1, FP * 3); arriveR = FP * 1.5; }
      if (myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt <= 30) speedCap = 0.25;
      else if (myTarget && dTgt < 16) reverse = true;
    } else if (regroup) {
      const farSide43 = partnerInside41 && centre && dHome <= centre.radius + FP * 8 && ((u.x - centre.x) * (partner41.x - centre.x) + (u.y - centre.y) * (partner41.y - centre.y) < 0);
      goal = farSide43 ? ptAt(1, FP * 3) : rallyPt; arriveR = FP * 1.5;
      if (myTarget && laneBlockedNow && dTgt <= 30 && dTgt >= 24) {
        const ct = clearLaneTile(myTarget.x, myTarget.y, true);
        if (ct) { goal = ct; arriveR = FP * 1.2; }
      }
      if (myTarget && dTgt < 24 && true) reverse = true;
    } else if (((s.ncN43 || 0) >= 120 || ncBlindFire43) && myTarget && !tgtLive && homeOb === centre && !partner41) {
      const ctKey43 = myTarget.id + ":" + (myTarget.x >> 16) + "," + (myTarget.y >> 16) + ":" + (tickNow / 25 | 0);
      if (s.ctKey43 !== ctKey43) { s.ctKey43 = ctKey43; s.ctS2c43 = dTgt <= 8 ? (clearLaneTile(myTarget.x, myTarget.y, true) || clearLaneRing35(myTarget.x, myTarget.y)) : null; }
      const ctS2 = s.ctS2c43;
      if (ctS2 && (s.ncN43 || 0) >= 160) {
        if (dTgt < 2 && (s.ncN43 || 0) >= 200) {
          const sd43 = (angleTo(u.x, u.y, myTarget.x, myTarget.y) + (s.sidestepDir || 1) * (FULL / 4)) & (FULL - 1);
          const srd43 = (sd43 / FULL) * 2 * Math.PI;
          goal = [u.x + Math.cos(srd43) * FP * 3, u.y + Math.sin(srd43) * FP * 3]; arriveR = FP * 1.2;
        } else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 2; }
      } else if (ctS2) { goal = ctS2; arriveR = FP * 1.2; if (Math.abs(angDiff(angleTo(u.x, u.y, ctS2[0], ctS2[1]), angleTo(u.x, u.y, myTarget.x, myTarget.y))) > FULL / 4) reverse = true; }
      else { goal = ptAt(1, FP * 8); arriveR = FP * 1.5; if (dTgt < 16) reverse = true; }
    } else if (focus51) {
      if (partner41 && myTarget && distT(partner41.x, partner41.y, myTarget.x, myTarget.y) <= 14) {
        const sa51 = Math.atan2(u.y - myTarget.y, u.x - myTarget.x);
        goal = [myTarget.x + Math.cos(sa51) * FP * 13, myTarget.y + Math.sin(sa51) * FP * 13]; arriveR = FP * 2; speedCap = 0.3;
      } else {
        goal = rallyPt; arriveR = FP * 1.5;
        if (myTarget && dTgt < 24) reverse = true;
      }
    } else if ((centreLeak || ctx.scoreFrozen || ctx.centreVacant || (ctx.lastStand && ctx.centreState && ctx.centreState.owner === 1 - SIDE)) && (!ctx.usInCentre || join40 || ((pairedEntryBreak || splitEntry37) && !fMbtInside37 && partnerWait37)) && homeOb === centre && (ctx.supportETA <= syncEta || leakEmergencyCommit || !ctx.otherMbtAlive || stallBreak || pairedEntryBreak || splitEntry37 || fireBreak30 || join40) && !kite50 && !orbit51) {
      if (ctx.enemyArmourInCentre >= 3 && ctx.fArmourNearCentre <= 2 && friends.some(f => f.kind === "scout")) {
        goal = ptAt(1, FP * 12); arriveR = FP * 1.5;
        if (myTarget && dTgt < 16) reverse = true;
      } else if (!join40 && (pairedEntryBreak || splitEntry37) && partnerWait37 && tickNow < centreOpens + 250 && dHome <= centre.radius + FP * 9 && friends.some(f => f.id !== u.id && f.kind === "mbt" && dist(f.x, f.y, centre.x, centre.y) > dHome + FP * 2)) {
        goal = ptAt(1, FP * 7); arriveR = FP * 1.5; speedCap = 0.3;
      } else if (join40) {
        goal = ptAt(1, -FP * 1); arriveR = FP * 1.2;
        if (dHome > centre.radius) {
          if (!s.join40Pos || dist(u.x, u.y, s.join40Pos[0], s.join40Pos[1]) > FP * 2) { s.join40Pos = [u.x, u.y]; s.join40Since = tickNow; }
          else if (tickNow - (s.join40Since || 0) > 60) { s.navEscalate = 1; s.escMinNext = 0; if (s.path && s.pi < s.path.length - 1) s.pi++; s.join40Pos = [u.x, u.y]; s.join40Since = tickNow; }
        }
      } else {
        goal = [centre.x, centre.y]; arriveR = FP * 2.0;
      }
    } else if (!myFlankTask && homeOb === centre && (dHome > centre.radius || (missileThreat && ctx.supportETA > 120 && hpFrac < 0.9 && dHome > centre.radius - FP * 3)) && bal.eN >= 2 && bal.eHp >= 360 && bal.eHp > Math.max(1, bal.fHpNear) * 1.15 && !soleInside) {
      goal = rallyPt; arriveR = FP * 1.5;
      if (myTarget && dTgt < 24 && true) reverse = true;
    } else if (commitBlocked) {
      if (bal.eN >= 2 && myTarget && dTgt <= 30) { goal = rallyPt; arriveR = FP * 1.5; }
      else if (dHome > homeOb.radius + FP * 20) { goal = rallyPt; arriveR = FP * 1.5; }
      else { goal = stageGoalFor(); arriveR = FP * 1.5; }
      if (myTarget && tgtIsArmour && lineBlocked(u.x, u.y, myTarget.x, myTarget.y)) {
        const ct = clearLaneTile(myTarget.x, myTarget.y);
        if (ct) { goal = ct; arriveR = FP * 1.2; }
      }
    } else if (iRelieve) {
      goal = rallyPt; arriveR = FP * 1.5; reverse = true;
    } else if (iSearch) {
      goal = searchPt; arriveR = FP * 6;
    } else if (kite50) {
      let near50 = aliveArm45[0], nd50 = 1e9;
      for (const m50 of aliveArm45) { const d50 = distT(u.x, u.y, m50.x, m50.y); if (d50 < nd50) { nd50 = d50; near50 = m50; } }
      if (nd50 > 26) { goal = [u.x, u.y]; arriveR = FP * 2; }
      else {
        const ka50 = Math.atan2(u.y - near50.y, u.x - near50.x);
        goal = [near50.x + Math.cos(ka50) * FP * 18, near50.y + Math.sin(ka50) * FP * 18]; arriveR = FP * 3;
        if (nd50 < 13) reverse = true;
      }
      speedCap = 0.35;
    } else if (orbit51) {
      const dTgtC51 = centre ? distT(myTarget.x, myTarget.y, centre.x, centre.y) : 999;
      if (centre && dTgtC51 <= centre.radius / FP + 2) {
        const oa51 = Math.atan2(u.y - myTarget.y, u.x - myTarget.x) + ((u.id % 2) ? 0.85 : -0.85);
        let gx51 = myTarget.x + Math.cos(oa51) * FP * 12, gy51 = myTarget.y + Math.sin(oa51) * FP * 12;
        const gd51 = distT(gx51, gy51, centre.x, centre.y), gMax51 = centre.radius / FP + 4;
        if (gd51 > gMax51) { const ca51 = Math.atan2(gy51 - centre.y, gx51 - centre.x); gx51 = centre.x + Math.cos(ca51) * FP * gMax51; gy51 = centre.y + Math.sin(ca51) * FP * gMax51; }
        goal = [gx51, gy51]; arriveR = FP * 1.5;
        if (dTgt < 8) reverse = true;
      } else {
        const oa51 = Math.atan2(u.y - myTarget.y, u.x - myTarget.x) + ((u.id % 2) ? 0.85 : -0.85);
        goal = [myTarget.x + Math.cos(oa51) * FP * 15, myTarget.y + Math.sin(oa51) * FP * 15]; arriveR = FP * 2;
        if (dTgt < 10) reverse = true;
      }
      speedCap = 0.5;
    } else if (disengage && !(soleInside && centreLeak) && !(armourFree && missileIsCentreHolder && huntMissile) && !emergencyHunt) {
      if (pairFocus45 && partner41 && distT(partner41.x, partner41.y, aliveArm45[0].x, aliveArm45[0].y) <= 14 && hpFrac >= 0.15) {
        const sa45 = Math.atan2(u.y - aliveArm45[0].y, u.x - aliveArm45[0].x);
        goal = [aliveArm45[0].x + Math.cos(sa45) * FP * 13, aliveArm45[0].y + Math.sin(sa45) * FP * 13]; arriveR = FP * 2; reverse = false; speedCap = 0.3;
      } else {
      const perp = (angleTo(homeOb.x, homeOb.y, fireTile[0], fireTile[1]) + FULL / 4) & (FULL - 1);
      const prad = (perp / FULL) * 2 * Math.PI;
      const lat = Math.sin(tickNow / 55 + u.id) * FP * 4;
      goal = [fireTile[0] + Math.cos(prad) * lat, fireTile[1] + Math.sin(prad) * lat];
      arriveR = FP * 1.5;
      if (myTarget && dTgt < 16) reverse = true;
      if (homeOb === centre && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && myTarget.hp <= 110 && dTgt <= 30 && friends.some(f => f.id !== u.id && f.kind === "mbt" && centre && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 2)) {
        goal = fireTile; arriveR = FP * 1.5; reverse = false; speedCap = 0.25;
      }
      if (myTarget && laneBlockedNow && dTgt <= 30 && (s.laneBlk35 || 0) >= 25 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && bal.eN <= 1 && !ctx.missileMem && !ctx.missileThreat && hpFrac < 0.35 && myLead < 0) {
        const ct = clearLaneRing35(myTarget.x, myTarget.y);
        if (ct) { goal = ct; arriveR = FP * 1.2; }
      }
      }
    } else if (myTarget && myTarget.kind === "missile" && bal.eN <= 1 && dTgt <= 20 && enemyArmourWeak27 && !floorChaseBlocked) {
      goal = [myTarget.x, myTarget.y]; arriveR = FP * 2;
    } else if (bandFocus42) {
      const bAngF = Math.atan2(centre.y - missileTgt.y, centre.x - missileTgt.x) + (primary ? 0 : 0.35);
      goal = [missileTgt.x + Math.cos(bAngF) * FP * 19, missileTgt.y + Math.sin(bAngF) * FP * 19]; arriveR = FP * 3;
    } else if (huntMissile27 && (distT(u.x, u.y, missileTgt.x, missileTgt.y) > 22 || (enemyArmourWeak27 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26) && (!missileLive27 || lineBlocked(u.x, u.y, missileTgt.x, missileTgt.y))))) {
      const losClear27 = missileLive27 && !lineBlocked(u.x, u.y, missileTgt.x, missileTgt.y);
      const close27 = enemyArmourWeak27 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26);
      const huntPt36 = (missileLive27 && armourFree) ? [missileLive27.x, missileLive27.y] : [missileTgt.x, missileTgt.y];
      if (!missileLive27 && missileTgt && distT(u.x, u.y, missileTgt.x, missileTgt.y) <= 24) s.huntNoContact44 = (s.huntNoContact44 || 0) + 1; else s.huntNoContact44 = 0;
      if ((s.huntNoContact44 || 0) > 60 && missileTgt) {
        const hcA44 = Math.atan2(u.y - missileTgt.y, u.x - missileTgt.x);
        goal = [missileTgt.x + Math.cos(hcA44) * FP * 13, missileTgt.y + Math.sin(hcA44) * FP * 13]; arriveR = FP * 2;
      }
      if (!goal && missileCovered42 && centre) {
        const cAng42 = Math.atan2(centre.y - missileTgt.y, centre.x - missileTgt.x);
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
        if (huntLatchOn47 && !missileLive27) { goal = predictPos(missileTgt, Math.min(200, Math.round(distT(u.x, u.y, missileTgt.x, missileTgt.y) * 7))); arriveR = FP * 2; }
        if (missileLive27 && losClear27 && armourFree && distT(u.x, u.y, missileLive27.x, missileLive27.y) <= 30) { speedCap = 0.3; arriveR = FP * 14; }
      }
    } else if (myTarget && dTgt <= 10 && (s.pbStall44 || 0) >= 50 && centreOpen) {
      const pbAng44 = angleTo(u.x, u.y, myTarget.x, myTarget.y);
      const pbSide44 = partner41 && Math.sin(((angleTo(u.x, u.y, partner41.x, partner41.y) - pbAng44) / FULL) * 2 * Math.PI) > 0 ? -1 : 1;
      const pbRad44 = ((pbAng44 + pbSide44 * (FULL / 4)) / FULL) * 2 * Math.PI;
      goal = [u.x + Math.cos(pbRad44) * FP * 3.5, u.y + Math.sin(pbRad44) * FP * 3.5]; arriveR = FP * 1;
      if ((s.pbStall44 || 0) >= 110) s.pbStall44 = 0;
    } else if (myTarget && laneBlockedNow && dTgt <= 16 && (s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && centreOpen && !floorChaseBlocked && hop36Pt) {
      goal = hop36Pt; arriveR = FP * 1.2;
    } else if (myTarget && laneBlockedNow && (s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && centreOpen && !floorChaseBlocked) {
      const ct43 = clearLaneRing35(myTarget.x, myTarget.y);
      goal = hop36Pt || ct43 || [myTarget.x, myTarget.y]; arriveR = FP * 1.2; speedCap = (hpFrac >= 0.35 && partner41) ? 0.3 : 1;
    } else if (myTarget && laneBlockedNow && dTgt >= 4 && !floorChaseBlocked) {
      if (bal.eN >= 2 && tgtFarFromCentre && !centreLeak && ((!primary && primaryInside) || missileThreat)) {
        const ct = clearLaneTile(myTarget.x, myTarget.y, true);
        goal = ct || ptAt(1, FP * 3); arriveR = FP * 1.2;
        if (dTgt < 16) reverse = true;
      } else if (hop36Pt && hopBand37) {
        goal = hop36Pt; arriveR = FP * 1.2;
      } else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 3.5; }
    } else if (myTarget && dTgt < 12 && tgtLive && !(laneBlockedNow && (s.laneBlk35 || 0) >= 50 && centreOpen && hop36Pt)) {
      goal = edgePtFor; arriveR = FP * 1.2; reverse = true;
    } else if (myTarget && dTgt <= 30 && dHome <= homeOb.radius + FP * 2) {
      if (!tgtLive) {
        if ((s.ncN43 || 0) >= 120 || ncBlindFire43) {
          const ctKey43b = myTarget.id + ":" + (myTarget.x >> 16) + "," + (myTarget.y >> 16) + ":" + (tickNow / 25 | 0);
          if (s.ctKey43b !== ctKey43b) { s.ctKey43b = ctKey43b; s.ctS2bc43 = (!partner41 && dTgt <= 8) ? (clearLaneTile(myTarget.x, myTarget.y, true) || clearLaneRing35(myTarget.x, myTarget.y)) : null; }
          const ctS2b = s.ctS2bc43;
          if (ctS2b) { goal = ctS2b; arriveR = FP * 1.2; if (Math.abs(angDiff(angleTo(u.x, u.y, ctS2b[0], ctS2b[1]), angleTo(u.x, u.y, myTarget.x, myTarget.y))) > FULL / 4) reverse = true; }
          else { goal = ptAt(1, FP * 8); arriveR = FP * 1.5; if (dTgt < 16) reverse = true; }
        } else if ((s.ncN43 || 0) >= 40 && partner41 && u.hp >= (s.ncHp43 || u.hp) - 10) {
          const ct43 = clearLaneTile(myTarget.x, myTarget.y) || clearLaneRing35(myTarget.x, myTarget.y);
          if (ct43) { goal = ct43; arriveR = FP * 1.2; if (dTgt < 16 && Math.abs(angDiff(angleTo(u.x, u.y, ct43[0], ct43[1]), angleTo(u.x, u.y, myTarget.x, myTarget.y))) > FULL / 4) reverse = true; }
          else { const side43 = (angleTo(u.x, u.y, myTarget.x, myTarget.y) + FULL / 4) & (FULL - 1); const rad43 = (side43 / FULL) * 2 * Math.PI; goal = [u.x + Math.cos(rad43) * FP * 4, u.y + Math.sin(rad43) * FP * 4]; arriveR = FP * 1.2; }
        }
        else if (floorChaseBlocked) { goal = occupierGoal(u, homeOb, false, primary ? 0 : 0.55); arriveR = FP * 0.4; }
        else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 3; }
      } else if (laneBlockedNow) {
        if ((s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && centreOpen && dTgt <= 16 && hop36Pt) {
          goal = hop36Pt; arriveR = FP * 1.2;
        } else if (floorChaseBlocked && (s.laneBlockN || 0) < 40) {
          goal = occupierGoal(u, homeOb, false, primary ? 0 : 0.55); arriveR = FP * 0.4;
        } else if ((s.laneBlk35 || 0) >= 50 && (myTarget.kind === "mbt" || myTarget.kind === "apc")) {
          const ct43 = hop36Pt || clearLaneRing35(myTarget.x, myTarget.y);
          if (ct43) { goal = ct43; arriveR = FP * 1.2; speedCap = (hpFrac >= 0.35 && partner41) ? 0.3 : 1; }
          else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 3.5; }
        } else if ((s.laneBlk35 || 0) >= 25 && (myTarget.kind === "mbt" || myTarget.kind === "apc") && bal.eN <= 1 && !ctx.missileMem && !ctx.missileThreat && hpFrac < 0.35 && myLead < 0) {
          const ct = clearLaneRing35(myTarget.x, myTarget.y);
          if (ct) { goal = ct; arriveR = FP * 1.2; }
          else { goal = [myTarget.x, myTarget.y]; arriveR = FP * 3.5; }
        } else if (dTgt > 10 && hpFrac > 0.4 && !disengage && !floorChaseBlocked) {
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
        s.laneBlockN = 15;
      } else if (armourMem40 >= 3 && bal.eN >= 2 && hpFrac < 0.6 && homeOb === centre && friends.some(f => f.kind === "scout")) {
        goal = ptAt(1, FP * 10); arriveR = FP * 1.5;
        if (myTarget && dTgt < 16) reverse = true;
      } else if (bal.outnumbered || ctx.enemyArmourNearCentre >= 2) {
        goal = occupierGoal(u, homeOb, true, primary ? 0 : 0.55);
        arriveR = FP * 1.0; speedCap = 0.55;
      } else if (u.reload > 30) {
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
      goal = occupierGoal(u, homeOb, false, primary ? 0 : 0.55);
      arriveR = FP * 1.0;
    } else {
      goal = edgePtFor;
      arriveR = FP * 2.2;
      if (myTarget && tgtIsArmour && bal.outnumbered && dTgt < 20 && hpFrac < 0.8) reverse = true;
    }
    if (defensive && primary && !myFlankTask && !huntTgt41 && !survive41 && !blindFar42 && !soleOrbit42 && !bandFocus42 && ctx.centreState && ctx.centreState.owner === SIDE) { goal = [centre.x, centre.y]; reverse = false; }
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
  if (myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt > 12 && dTgt <= 30 && (s.pbStall44 || 0) >= 120 && lineBlocked(u.x, u.y, myTarget.x, myTarget.y) && !huntTgt41 && !survive41 && !myFlankTask && !huntArty) {
    const d44 = Math.max(1, dist(u.x, u.y, myTarget.x, myTarget.y));
    goal = [myTarget.x + (u.x - myTarget.x) / d44 * FP * 11, myTarget.y + (u.y - myTarget.y) / d44 * FP * 11];
    arriveR = FP * 1.5; reverse = false;
  }
  if (!ctx.otherMbtAlive && goal && !huntArty && distT(u.x, u.y, goal[0], goal[1]) > 6 && Math.abs(u.speed) < 800 && u.reload === 0) {
    s.crawl45 = (s.crawl45 || 0) + 1;
    if (s.crawl45 > 80) {
      speedCap = 1; s.navEscalate = 1;
      if (s.crawl45 % 80 === 0) { s.path = null; s.lastRepath = -999; if (!repathQueue.includes(u.id)) repathQueue.push(u.id); }
    }
  } else s.crawl45 = 0;
  if (goal && myFlankTask && centre) {
    const gd45 = distT(u.x, u.y, goal[0], goal[1]);
    if (s.flankVia45) {
      const vd45 = distT(u.x, u.y, s.flankVia45[0], s.flankVia45[1]);
      if (vd45 <= 6 || tickNow - (s.flankViaT45 || 0) > 700) { s.flankVia45 = null; s.flankBest45 = gd45; s.flankBestT45 = tickNow; s.flankViaBest45 = null; }
      else {
        goal = s.flankVia45; arriveR = FP * 2;
        if (s.flankViaBest45 == null || vd45 < s.flankViaBest45 - 2) { s.flankViaBest45 = vd45; s.flankViaBestT45 = tickNow; }
        else if (tickNow - (s.flankViaBestT45 || 0) > 70) {
          s.flankViaBestT45 = tickNow;
          s.navEscalate = 1; s.escMinNext = 0; s.path = null; s.lastRepath = -999; s.stepGoal = null; s.viaGoal = null;
          if (!repathQueue.includes(u.id)) repathQueue.push(u.id);
          if (partner41 && distT(partner41.x, partner41.y, u.x, u.y) < 14) {
            const pa45 = Math.atan2(u.y - partner41.y, u.x - partner41.x);
            s.flankVia45 = [s.flankVia45[0] + Math.cos(pa45) * FP * 4, s.flankVia45[1] + Math.sin(pa45) * FP * 4];
          }
        }
      }
    } else if (gd45 > 18) {
      if (s.flankBest45 == null || gd45 < s.flankBest45 - 1) { s.flankBest45 = gd45; s.flankBestT45 = tickNow; }
      else if (tickNow - (s.flankBestT45 || 0) > 90) {
        s.flankVia45 = Math.abs(goal[1] - centre.y) > FP * 12 ? [goal[0], centre.y] : [centre.x + (goal[0] > centre.x ? FP * 12 : -FP * 12), goal[1]];
        s.flankViaT45 = tickNow;
        goal = s.flankVia45; arriveR = FP * 2;
      }
    } else { s.flankBest45 = gd45; s.flankBestT45 = tickNow; }
  } else if (!myFlankTask) { s.flankVia45 = null; s.flankBest45 = null; }
  if (myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt < 3 && (s.pbDead45 || 0) >= 2 && !myFlankTask) {
    const ba45 = Math.atan2(u.y - myTarget.y, u.x - myTarget.x);
    let gx45 = myTarget.x + Math.cos(ba45) * FP * 4.5, gy45 = myTarget.y + Math.sin(ba45) * FP * 4.5;
    if (homeOb === centre && centre && dist(gx45, gy45, centre.x, centre.y) > centre.radius * 0.95) { const ca45 = Math.atan2(gy45 - centre.y, gx45 - centre.x); gx45 = centre.x + Math.cos(ca45) * centre.radius * 0.95; gy45 = centre.y + Math.sin(ca45) * centre.radius * 0.95; }
    goal = [gx45, gy45]; arriveR = FP * 1; reverse = true;
  }
  if (false && goal && homeOb && !myFlankTask && centreOpen) {
    const dH49 = dist(u.x, u.y, homeOb.x, homeOb.y);
    if (dH49 > homeOb.radius && dH49 <= homeOb.radius + FP * 4 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 20)) { goal = [homeOb.x, homeOb.y]; arriveR = FP * 0.5; reverse = false; }
  }
  if (goal && !huntArty) moveToward(u, goal, arriveR, order, { reverse, speedCap: reverse ? 0.85 : speedCap, friends, rush33: !commitPhase && homeOb === centre && !myFlankTask && (MAP.family === "city" || MAP.family === "bridge"), rush38: (s.crawl45 || 0) > 80 || screenedSearch44 || (homeOb === centre && !myFlankTask && dHome > centre.radius + FP * 18 && bal.eN === 0 && friends.some(f => f.id !== u.id && f.kind === "mbt" && (unitState.get(f.id)?.commitWaitSince || 0) > 0)) });
  if (myTarget && tgtIsArmour && dTgt <= 30 && homeOb === centre && dHome <= centre.radius + FP * 4 && !huntArty && !screenedSearch44 && (Math.abs(u.speed) < 2500 || dTgt >= 10) && ((ctx.enemyArmourInCentre >= 1 && (armourMem40 >= 3 || (armourMem40 >= 2 && ctx.armourOnlySeen34 && ctx.flankLeakUnknown34))) || loneArm41 || (!partner41 && tgtLive && dTgt <= 16 && Math.abs(u.speed) < 2500) || (!partner41 && (s.ncN43 || 0) >= 40 && dTgt <= 8 && Math.abs(angDiff(u.heading, angleTo(u.x, u.y, myTarget.x, myTarget.y))) > FULL / 6))) {
    const tgtBear39 = angleTo(u.x, u.y, myTarget.x, myTarget.y);
    const goalBear39 = goal ? angleTo(u.x, u.y, goal[0], goal[1]) : tgtBear39;
    const off39 = loneArm41 ? 0 : clamp(angDiff(tgtBear39, goalBear39), -Math.round(FULL / 6 * 0.9), Math.round(FULL / 6 * 0.9));
    const dd39 = angDiff(u.heading, (tgtBear39 + off39) & (FULL - 1));
    order.steer = clamp(Math.round((dd39 / spec.turnRate) * FP), -FP, FP);
  }
  const missileLive = o.contacts.find(c => c.kind === "missile") || null;
  const closeArmourFocus27 = focus && (focus.kind === "mbt" || focus.kind === "apc") && distT(u.x, u.y, focus.x, focus.y) <= 20;
  let liveTarget = ((huntMissile || huntLatchOn47 || (emergencyHunt && !closeArmourFocus27)) && missileLive) ? missileLive : (focus && focus.kind !== "drone" ? focus : null);
  if (huntTgt41) { const hc41 = o.contacts.find(c => c.id === huntTgt41.id); if (hc41) liveTarget = hc41; }
  else if (ctx.parkedSquad41 && (armourMem40 >= 3 || lead41 > 800) && !missileAlive41) {
    const pc41 = o.contacts.find(c => c.id === ctx.parkedSquad41.id);
    if (pc41 && distT(u.x, u.y, pc41.x, pc41.y) <= 30) liveTarget = pc41;
  }
  const fireable33 = (c) => {
    if (!c || c.kind === "drone") return false;
    const dd = dist(u.x, u.y, c.x, c.y);
    if (dd > spec.gun.maxRange) return false;
    const aimP = predictPos(c, Math.max(1, Math.round(dd / spec.gun.shellSpeed)));
    if (lineBlocked(u.x, u.y, aimP[0], aimP[1]) || friendlyInLane(u, aimP[0], aimP[1], friends)) return false;
    const softT = c.kind === "missile" || c.kind === "artillery";
    return Math.abs(u.speed) < 1500 || dd < FP * 16 || (dd < FP * 22 && Math.abs(u.speed) < 4500) || (softT && dd < FP * 26 && Math.abs(u.speed) < 8000);
  };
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
  if (missileLive && !huntTgt41 && !finishArm43 && fireable33(missileLive) && !(focus && (focus.kind === "mbt" || focus.kind === "apc") && focus.hpFrac < FP * 0.55 && distT(u.x, u.y, focus.x, focus.y) <= 20) && (!focus || !fireable33(focus) || !primary || blindActive || missileLive.hpFrac < FP * 0.55)) liveTarget = missileLive;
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
    if (liveTarget.kind !== "missile" && liveTarget.kind !== "artillery") return false;
    const aimP = predictPos(liveTarget, Math.max(1, Math.round(dd / spec.gun.shellSpeed)));
    return lineBlocked(u.x, u.y, aimP[0], aimP[1]) || friendlyInLane(u, aimP[0], aimP[1], friends);
  })();
  if (focusBlocked33) {
    let fb = null, fbScore = -1e9;
    for (const c of o.contacts) {
      if (c.kind !== "missile" && c.kind !== "artillery" && c.kind !== "mbt" && c.kind !== "apc") continue;
      if (pairC48 && liveTarget && liveTarget.id === pairC48.id && (c.kind === "mbt" || c.kind === "apc") && c.id !== pairC48.id) continue;
      if (!fireable33(c)) continue;
      let sc = c.kind === "missile" ? 40 : c.kind === "artillery" ? 25 : (c.hpFrac < FP * 0.55 ? 30 : 20);
      sc += (1 - c.hpFrac / FP) * 20 - distT(u.x, u.y, c.x, c.y) * 0.2;
      if (sc > fbScore) { fbScore = sc; fb = c; }
    }
    if (fb) liveTarget = fb;
  }
  if (liveTarget && ((huntTgt41 && liveTarget.id === huntTgt41.id) || (ctx.parkedSquad41 && liveTarget.id === ctx.parkedSquad41.id)) && focus && focus.id !== liveTarget.id && (focus.kind === "mbt" || focus.kind === "apc") && distT(u.x, u.y, focus.x, focus.y) <= 14 && (s.pbStall44 || 0) >= 45 && !fireable33(liveTarget)) liveTarget = focus;
  if (!liveTarget && myTarget && dTgt <= 30) order.aimAt = [Math.round(myTarget.x), Math.round(myTarget.y)];
  if (liveTarget) {
    const d = dist(u.x, u.y, liveTarget.x, liveTarget.y);
    const flight = Math.max(1, Math.round(d / spec.gun.shellSpeed));
    const aim = predictPos(liveTarget, flight);
    order.aimAt = [Math.round(aim[0]), Math.round(aim[1])];
    const aligned = Math.abs(angDiff(u.turret, angleTo(u.x, u.y, aim[0], aim[1]))) <= (d <= FP * 12 ? spec.turretRate + spec.gun.aimTolerance : spec.gun.aimTolerance);
    const steady = Math.abs(u.speed) < 1500;
    const softTgt33 = liveTarget.kind === "missile" || liveTarget.kind === "artillery";
    const huntFire36 = softTgt33 && (huntMissile || emergencyHunt || huntLatchOn47) && (armourFree || huntLatchOn47) && d < FP * 30 && Math.abs(u.speed) < 8000;
    if (u.reload === 0 && u.ammo !== 0 && aligned && d <= spec.gun.maxRange && (steady || d < FP * 16 || (d < FP * 22 && Math.abs(u.speed) < 4500) || (softTgt33 && d < FP * 26 && Math.abs(u.speed) < 8000) || huntFire36)) {
      const armourTgt49 = liveTarget.kind === "mbt" || liveTarget.kind === "apc";
      const laneOk49 = shellLaneClear45(u.x, u.y, aim[0], aim[1]) || (!lineBlocked(u.x, u.y, aim[0], aim[1]) && (!armourTgt49 || d < FP * 16 || (s.pbStall44 || 0) >= 60));
      if (laneOk49 && !friendlyLaneBlock45(u, aim[0], aim[1], friends, R.units[liveTarget.kind].radius, s.pbStall44 || 0)) {
        order.fire = [Math.round(aim[0]), Math.round(aim[1])];
        s.sidestepUntil = tickNow + 36;
        s.sidestepDir = -(s.sidestepDir || 1);
      }
    }
  }
  if (!order.fire && u.reload === 0 && u.ammo !== 0 && !ctx.otherMbtAlive && liveTarget && liveTarget.kind === "missile" && liveTarget.hpFrac > FP * 0.5 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && myTarget.hpFrac > 0 && myTarget.hpFrac <= FP * 0.16 && dTgt <= 10 && tickNow - myTarget.last < 250 && Math.abs(u.speed) < 4500) {
    const mfFlight44 = Math.max(1, Math.round(dist(u.x, u.y, myTarget.x, myTarget.y) / spec.gun.shellSpeed));
    const mfAim44 = predictPos(myTarget, mfFlight44);
    order.aimAt = [Math.round(mfAim44[0]), Math.round(mfAim44[1])];
    if (Math.abs(angDiff(u.turret, angleTo(u.x, u.y, mfAim44[0], mfAim44[1]))) <= spec.gun.aimTolerance && (shellLaneClear45(u.x, u.y, mfAim44[0], mfAim44[1]) || !lineBlocked(u.x, u.y, mfAim44[0], mfAim44[1])) && !friendlyLaneBlock45(u, mfAim44[0], mfAim44[1], friends, R.units[myTarget.kind].radius, s.pbStall44 || 0)) {
      order.fire = [Math.round(mfAim44[0]), Math.round(mfAim44[1])];
    }
  }
  if (!order.fire && u.reload === 0 && u.ammo !== 0 && myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt <= 14 && tickNow - myTarget.last <= ((myTarget.speed || 0) < 2500 ? 400 : 150) && (myTarget.speed || 0) < 2500 && (s.pbStallNoLive44 || 0) >= (armourMem40 >= 2 ? 20 : 30) && !ctx.missileThreat && Math.abs(u.speed) < 6000 && (!liveTarget || ((s.laneBlk35 || 0) >= 30 && liveTarget.id !== myTarget.id && !shellLaneClear45(u.x, u.y, liveTarget.x, liveTarget.y)))) {
    const mfFlight45 = Math.max(1, Math.round(dist(u.x, u.y, myTarget.x, myTarget.y) / spec.gun.shellSpeed));
    const mfAim45 = predictPos(myTarget, mfFlight45);
    order.aimAt = [Math.round(mfAim45[0]), Math.round(mfAim45[1])];
    if (Math.abs(angDiff(u.turret, angleTo(u.x, u.y, mfAim45[0], mfAim45[1]))) <= spec.turretRate + spec.gun.aimTolerance && shellLaneClear45(u.x, u.y, mfAim45[0], mfAim45[1]) && !friendlyLaneBlock45(u, mfAim45[0], mfAim45[1], friends, R.units[myTarget.kind].radius, s.pbStall44 || 0)) {
      order.fire = [Math.round(mfAim45[0]), Math.round(mfAim45[1])];
    }
  }
  if (myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc")) {
    if (s.pbDeadId45 !== myTarget.id) { s.pbDeadId45 = myTarget.id; s.pbDead45 = 0; s.pbDeadHp45 = myTarget.hpFrac; }
    if (myTarget.hpFrac < (s.pbDeadHp45 ?? myTarget.hpFrac)) { s.pbDead45 = 0; s.pbDeadHp45 = myTarget.hpFrac; }
    if (order.fire && dTgt < 3) s.pbDead45 = (s.pbDead45 || 0) + 1;
    if (dTgt >= 3.5) s.pbDead45 = 0;
  } else { s.pbDead45 = 0; s.pbDeadId45 = null; }
  if (order.fire && s.finishLatch46 && myTarget && myTarget.id === s.finishLatch46.id) s.latchFired46 = s.finishLatch46.id;
  if (myTarget && dTgt <= 30 && u.reload === 0 && !order.fire) s.pbStall44 = (s.pbStall44 || 0) + 1; else s.pbStall44 = 0;
  {
    const armNear48 = o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 20) || ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 150 && distT(u.x, u.y, m.x, m.y) <= 20);
    const fireable48 = u.reload === 0 && (armNear48 || (s.laneStall48 || 0) > 0) && o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 30 && (shellLaneClear45(u.x, u.y, c.x, c.y) || !lineBlocked(u.x, u.y, c.x, c.y)) && !friendlyLaneBlock45(u, c.x, c.y, friends, R.units[c.kind].radius, s.laneStall48 || 0));
    if (armNear48 && !fireable48 && u.reload === 0 && !order.fire && !huntMissile && !huntLatchOn47 && !emergencyHunt) s.laneStall48 = (s.laneStall48 || 0) + dt49;
    else if (fireable48 || order.fire) s.laneStall48 = 0;
  }
  const blindArm46 = myTarget && (myTarget.kind === "mbt" || myTarget.kind === "apc") && dTgt <= 14 && !o.contacts.some(c => c.id === myTarget.id) && tickNow - myTarget.last >= 60;
  s.blindStall46 = blindArm46 ? (s.blindStall46 || 0) + 1 : 0;
  s.liveStreak44 = liveTarget ? (s.liveStreak44 || 0) + 1 : 0;
  if (myTarget && dTgt <= 30 && u.reload === 0 && !order.fire && !liveTarget) s.pbStallNoLive44 = (s.pbStallNoLive44 || 0) + 1; else if (order.fire) s.pbStallNoLive44 = 0;
}
function artyLogic(u, order, ctx) {
  const { o, focus, memList, centre, centreLeak, leaks, hpFrac, friends, mbt, missileMem, missileThreat } = ctx;
  const spec = R.units.artillery;
  if (u.ammo === 0 || (u.ammo <= 2 && !centreLeak)) {
    const arrived = moveToward(u, spawnPt, FP * 1.5, order, {});
    if (arrived) order.throttle = 0;
    const near = o.contacts.find(c => distT(u.x, u.y, c.x, c.y) <= 8);
    if (near && u.reload2 === 0) order.fire = true;
    if (u.ammo === 0) return;
  }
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
    const toThreat = angleTo(ref.x, ref.y, threat.x, threat.y);
    const mine = angleTo(ref.x, ref.y, u.x, u.y);
    let dir = angDiff(mine, toThreat) >= 0 ? -1 : 1;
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
  const close = o.contacts.find(c => distT(u.x, u.y, c.x, c.y) <= 8);
  if (close && u.reload2 === 0 && !order.fire) {
    const dd = angDiff(u.heading, angleTo(u.x, u.y, close.x, close.y));
    order.steer = clamp(Math.round((dd / spec.turnRate) * FP), -FP, FP);
    if (Math.abs(dd) < 200) order.fire = true;
  }
}
function occupierGoal(u, ob, threatened, angOff, fracOverride) {
  const sweep = Math.sin(tickNow / 41 + (u.id % 3)) * (threatened ? 0.4 : 0.8);
  const a = ob.edgeAng + Math.round(((angOff || 0) + sweep) * (FULL / (2 * Math.PI)));
  const rad = (a / FULL) * 2 * Math.PI;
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
  const ffScout48 = (ctx.flankFinish48 && ctx.flankFinish48.unitId === u.id) ? ctx.flankFinish48 : null;
  const tgtEff48 = ffScout48 ? (o.contacts.find(c => c.id === ffScout48.holder.id) || tgt) : tgt;
  let goal = null, arriveR = FP * 1.2, fleeing = false;
  const myFlankTask = (ctx.flankTasks || []).find(t => t.unitId === u.id) || null;
  st(u).flankNav = (myFlankTask || duty === "flank") ? 1 : 0;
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
    if (mbtNearMe && mbtNearOb(ob)) return null;
    const partnerBO33 = myFlankTask && myFlankTask.partnerId != null ? friends.find(f => f.id === myFlankTask.partnerId) : null;
    if (partnerBO33 && (partnerBO33.kind === "mbt" || partnerBO33.kind === "apc") && (ctx.flankTasks || []).some(t => t.unitId === partnerBO33.id && t.idx === myFlankTask.idx) && dist(partnerBO33.x, partnerBO33.y, ob.x, ob.y) <= FP * 36) return null;
    const th = flankThreatOf(ob);
    if (th.n >= 2) return th;
    if (!myFlankTask && th.nearScoutN >= 2 && th.nearestD < 20) return th;
    if (th.n === 1 && !mbtNearOb(ob) && hpFrac < 0.5 && th.hpSum > 0.3) return th;
    const armourFreeBO36 = !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400);
    if (armourFreeBO36 && droneThreat && th.nearest && th.nearest.kind === "missile" && th.nearestD < 40) return th;
    return null;
  };
  const droneC42 = o.contacts.find(c => c.kind === "drone" && distT(u.x, u.y, c.x, c.y) <= 44) || ctx.memList.filter(m => m.kind === "drone" && tickNow - m.last < 300).sort((a, b) => distT(u.x, u.y, a.x, a.y) - distT(u.x, u.y, b.x, b.y))[0] || null;
  const huntDraftOk42 = ctx.draftOk44;
  const droneHunt42 = !!(blindFire && huntDraftOk42 && tickNow - blindFire.tick < 700 && hpFrac > 0.3 && droneC42 && centre && ctx.enemyArmourInCentre === 0 && friends.some(f => (f.kind === "mbt" || f.kind === "apc") && dist(f.x, f.y, centre.x, centre.y) <= centre.radius + FP * 2) && !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && distT(droneC42.x, droneC42.y, m.x, m.y) <= 30) && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 26));
  if (droneHunt42) {
    goal = predictPos(droneC42, 18); arriveR = FP * 5;
  } else if (myFlankTask) {
    const ob = objectives[myFlankTask.idx];
    const boT = ob ? flankBreakOff(ob) : null;
    if (ob && boT) {
      goal = standoffPt(ob, boT); arriveR = FP * 2;
      if (boT.nearestD < 20) fleeing = true;
      const sB = st(u);
      if (!sB.boEscAt || tickNow - sB.boEscAt > 300) { sB.boEscAt = tickNow; sB.navEscalate = 1; sB.path = null; sB.lastRepath = -999; sB.stepGoal = null; sB.viaGoal = null; if (!repathQueue.includes(u.id)) repathQueue.push(u.id); }
    } else if (ob) {
      const dObT = distT(u.x, u.y, ob.x, ob.y);
      const partner33 = myFlankTask.partnerId != null ? friends.find(f => f.id === myFlankTask.partnerId) : null;
      const pairWait33 = partner33 && (partner33.kind === "mbt" || partner33.kind === "apc") && (ctx.flankTasks || []).some(t => t.unitId === partner33.id && t.idx === myFlankTask.idx) && distT(partner33.x, partner33.y, ob.x, ob.y) > 18 && dObT <= ob.radius / FP + 12;
      if (pairWait33) {
        const a33 = angleTo(ob.x, ob.y, centre ? centre.x : u.x, centre ? centre.y : u.y);
        const rad33 = (a33 / FULL) * 2 * Math.PI;
        goal = [ob.x + Math.cos(rad33) * (ob.radius + FP * 10), ob.y + Math.sin(rad33) * (ob.radius + FP * 10)];
        arriveR = FP * 2;
      }
      const softHolder33 = o.contacts.find(c => (c.kind === "scout" || c.kind === "drone" || c.kind === "engineer") && dist(c.x, c.y, ob.x, ob.y) <= ob.radius + FP * 2) || null;
      if (pairWait33) {  }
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
        goal = [ob.x, ob.y]; arriveR = FP * 1.0;
      }
    }
  }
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
    const droneC = o.contacts.find(c => c.kind === "drone" && distT(u.x, u.y, c.x, c.y) <= 34);
    const otherInside = centre && friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius);
    const iAmCentre = duty && duty.centre === u.id;
    const droneCovered42 = droneC && ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400 && distT(droneC.x, droneC.y, m.x, m.y) <= 30);
    if (droneC && !droneCovered42 && huntDraftOk42 && hpFrac > 0.3 && (otherInside || (!iAmCentre && !ctx.centreLeak))) {
      goal = predictPos(droneC, 18); arriveR = FP * 6;
    } else if (!droneC && blindFire && huntDraftOk42 && tickNow - blindFire.tick < 700 && !ctx.missileMem && otherInside && hpFrac > 0.3) {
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
        const base44 = angleTo(centre.x, centre.y, enemySpawnPt[0], enemySpawnPt[1]);
        const a44 = base44 + Math.round(Math.sin(tickNow / 170) * 0.6 * FULL / (2 * Math.PI));
        const rad44 = (a44 / FULL) * 2 * Math.PI;
        goal = [centre.x + Math.cos(rad44) * FP * 30, centre.y + Math.sin(rad44) * FP * 30];
        arriveR = FP * 5;
      }
    }
  }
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
        if (dArm < 16) { sLs.lsMode = "contest"; goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4; }
        else { sLs.lsMode = "flank"; goal = occupierGoal(u, ef, false); arriveR = FP * 0.4; }
      } else {
        if (sLs.lsMode === "flank" && ef && dArm <= 14 && hpFrac >= 0.4) { goal = occupierGoal(u, ef, false); arriveR = FP * 0.4; }
        else if (dArm < 7 || hpFrac < 0.4) {
          if (ef) { sLs.lsMode = "flank"; goal = occupierGoal(u, ef, false); arriveR = FP * 0.4; }
          else { sLs.lsMode = "contest"; goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4; }
        } else { sLs.lsMode = "contest"; goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4; }
      }
    } else if (!ctx.usInCentre && (duty === "centre" || !mbtAlive)) {
      sLs.lsMode = "contest"; goal = occupierGoal(u, centre, ctx.enemyArmourNearCentre > 0, 0, 0.85); arriveR = FP * 0.4;
    } else if (ef && !mbtHurt && ctx.usInCentre) {
      sLs.lsMode = "flank"; goal = occupierGoal(u, ef, false); arriveR = FP * 0.4;
    } else if (ef && mbtAlive && !ctx.usInCentre && duty !== "centre") {
      sLs.lsMode = "flank"; goal = occupierGoal(u, ef, false); arriveR = FP * 0.4;
    } else {
      sLs.lsMode = "contest"; goal = occupierGoal(u, centre, true, 0, 0.92); arriveR = FP * 0.4;
    }
    if (goal && dArm < 9 && sLs.lsMode === "contest") fleeing = true;
  }
  if (!goal && duty === "centre" && centre) {
    const reliefInside = friends.some(f => f.id !== u.id && dist(f.x, f.y, centre.x, centre.y) <= centre.radius);
    const armourFree36 = !ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc") && tickNow - m.last < 400);
    if (tickNow < centreOpens - 30) {
      const farState = farFlank ? stObj(farFlankIdx) : null;
      const enemyArmourAtCentre = armorCountNear(centre, FP * 10) > 0;
      const raidArmourNear49 = ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 200 && distT(u.x, u.y, m.x, m.y) <= 28);
      const raidOk = farFlank && tickNow < 260 && !enemyArmourAtCentre && !raidArmourNear49 && !(farState && farState.owner === SIDE) && armorCountNear(farFlank, FP * 8) === 0 && hpFrac > 0.6;
      if (raidOk) { goal = occupierGoal(u, farFlank, false); arriveR = FP * 0.4; }
      else {
        const mbtNearStage = friends.some(f => (f.kind === "mbt" || f.kind === "apc") && dist(f.x, f.y, centre.stagePt[0], centre.stagePt[1]) <= FP * 20);
        const armourNearStage = ctx.memList.some(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.stagePt[0], centre.stagePt[1]) <= FP * 22);
        const missileCover = missileThreat && droneThreat && armourFree36;
        if ((mbtNearStage || !armourNearStage || !mbt || tickNow >= centreOpens - 150) && !missileCover) { goal = centre.stagePt; arriveR = FP * 1.5; }
        else {
          const a = angleTo(mbt.x, mbt.y, centre.x, centre.y);
          const rad = (a / FULL) * 2 * Math.PI;
          goal = [mbt.x + Math.cos(rad) * FP * 6, mbt.y + Math.sin(rad) * FP * 6];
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
      const armourNearScout2 = ctx.memList.some(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && distT(u.x, u.y, m.x, m.y) <= 18);
      const missileNearScout36 = ctx.memList.some(m => m.kind === "missile" && tickNow - m.last < 240 && distT(u.x, u.y, m.x, m.y) <= 40);
      if ((armourNearScout2 || missileNearScout36) && droneThreat && mbt && distT(u.x, u.y, mbt.x, mbt.y) > 16) {
        const a = angleTo(mbt.x, mbt.y, centre.x, centre.y);
        const rad = (a / FULL) * 2 * Math.PI;
        goal = [mbt.x + Math.cos(rad) * FP * 6, mbt.y + Math.sin(rad) * FP * 6];
        arriveR = FP * 1.5;
      }
      const armourMassNearScout = ctx.memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && distT(u.x, u.y, m.x, m.y) <= 22).length;
      const armourMassAtCentre = centre ? ctx.memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && dist(m.x, m.y, centre.x, centre.y) <= FP * 30).length : 0;
      const mbtBehind29 = mbt && centre && distT(mbt.x, mbt.y, centre.x, centre.y) > 14;
      const paceNear29 = armourMassNearScout >= 2 && tickNow < centreOpens - 60 && mbt && distT(u.x, u.y, mbt.x, mbt.y) > 10;
      const droneAtCentre30 = ctx.droneCentre30;
      const mbtFar30 = ctx.mbtFar30;
      const scoutAhead34 = mbt && centre && distT(u.x, u.y, centre.x, centre.y) < distT(mbt.x, mbt.y, centre.x, centre.y) - 3;
      const paceCentre29 = ((armourMassAtCentre >= 2 && mbtBehind29 && !droneThreat) || (armourMassAtCentre >= 1 && droneAtCentre30 && mbtFar30)) && tickNow < centreOpens - 45 && mbt && (distT(u.x, u.y, mbt.x, mbt.y) > 12 || (mbtBehind29 && scoutAhead34));
      const armourMass26 = ctx.memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "missile") && distT(u.x, u.y, m.x, m.y) <= 26).length;
      const armourMass30 = ctx.memList.filter(m => tickNow - m.last < 200 && (m.kind === "mbt" || m.kind === "missile") && distT(u.x, u.y, m.x, m.y) <= 30).length;
      const paceMass33 = armourMass30 >= 3 && tickNow < centreOpens - 45 && mbt && (distT(u.x, u.y, mbt.x, mbt.y) > 10 || scoutAhead34);
      const paceMissile36 = armourFree36 && droneThreat && tickNow < centreOpens - 45 && mbt && ctx.memList.some(m => m.kind === "missile" && tickNow - m.last < 240 && distT(u.x, u.y, m.x, m.y) <= 40);
      if ((paceNear29 && !droneThreat) || paceCentre29 || paceMass33 || paceMissile36) {
        if (droneThreat || missileThreat) fleeing = true;
        const sP = st(u);
        if (!sP.paceEscAt || tickNow - sP.paceEscAt > 120) { sP.paceEscAt = tickNow; sP.navEscalate = 1; sP.path = null; sP.lastRepath = -999; sP.stepGoal = null; sP.viaGoal = null; if (!repathQueue.includes(u.id)) repathQueue.push(u.id); }
        const a = angleTo(mbt.x, mbt.y, centre.x, centre.y);
        const rad = (a / FULL) * 2 * Math.PI;
        const shadowOff34 = paceMass33 ? -4 : 6;
        goal = [mbt.x + Math.cos(rad) * FP * shadowOff34, mbt.y + Math.sin(rad) * FP * shadowOff34];
        arriveR = FP * 1.5;
      }
      if (tgt && tgt.kind === "drone" && !paceCentre29) {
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
      goal = occupierGoal(u, farFlank, armorCountNear(farFlank, FP * 6) > 0);
      arriveR = FP * 1.0;
    } else {
      const threatened = ctx.enemyArmourInCentre > 0 || (ctx.enemyArmourNearCentre > 0 && !ctx.mbtSupportNearCentre);
      const noArmour = !friends.some(f => f.kind === "mbt" || f.kind === "apc");
      const mis = ctx.missileMem && tickNow - ctx.missileMem.last < 300 ? ctx.missileMem : null;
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
        const massCentre = ctx.enemyArmourInCentre >= 3;
        const pairStandoff30 = ctx.enemyArmourNearCentre >= 2 && !ctx.mbtSupportNearCentre;
        const armourMem48 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 1200).length;
        const nearestMbtDC48 = friends.filter(f => f.kind === "mbt").reduce((mn, f) => Math.min(mn, distT(f.x, f.y, centre.x, centre.y)), 999);
        const escort48 = armourMem48 >= 3 && ctx.enemyArmourNearCentre >= 2 && nearestMbtDC48 > 12;
        const droneSpot33 = ctx.memList.some((m) => m.kind === "drone" && tickNow - m.last <= 120 && distT(m.x, m.y, centre.x, centre.y) <= 30);
        const missileBand33 = missileThreat && ctx.missileMem && dist(ctx.missileMem.x, ctx.missileMem.y, centre.x, centre.y) <= centre.radius + FP * 20 && !droneSpot33;
        const edgeHug = massCentre || (ctx.enemyArmourInCentre >= 2 && !ctx.mbtSupportNearCentre) || (noArmour && ctx.enemyArmourInCentre >= 1) || missileBand33;
        if ((massCentre && !ctx.mbtSupportNearCentre) || pairStandoff30 || escort48) {
          fleeing = true;
          const dx = u.x - centre.x, dy = u.y - centre.y;
          const dd = Math.max(1, Math.sqrt(dx * dx + dy * dy));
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
    if (centre && centreOpen && (ctx.handover || ((ctx.centreLeak || !ctx.usInCentre) && !friends.some(f => f.kind === "mbt" || f.kind === "apc")))) {
      goal = occupierGoal(u, centre, true); arriveR = FP * 0.4;
    } else {
    const s = stObj(nearFlankIdx);
    const weHoldFlank = s && s.owner === SIDE && s.state === "held";
    const armourHere = armorCountNear(nearFlank, FP * 6);
    if (weHoldFlank && ctx.flankQuiet && farFlank && !(stObj(farFlankIdx) && stObj(farFlankIdx).owner === SIDE) && armorCountNear(farFlank, FP * 8) <= 1 && !defensive && ctx.centreEmptyDur === 0) {
      goal = occupierGoal(u, farFlank, armorCountNear(farFlank, FP * 6) > 0);
      arriveR = FP * 1.0;
    } else if (weHoldFlank && ctx.flankQuiet && centre && ctx.centreLeak && ctx.centreDutyInside === false) {
      goal = occupierGoal(u, centre, true);
      arriveR = FP * 1.0;
    } else {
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
  if (false && !friends.some(f => (f.kind === "mbt" || f.kind === "apc") && f.alive)) {
    const armMem44 = ctx.memList.filter(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 600);
    if (armMem44.length) {
      let near44 = null, nd44 = 1e9;
      for (const m of armMem44) { const dd = distT(u.x, u.y, m.x, m.y); if (dd < nd44) { nd44 = dd; near44 = m; } }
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
  if (false && goal && hpFrac < 0.5 && Math.abs(u.speed) < 1200) {
    const blocker44 = friends.find(f => f.id !== u.id && f.kind === "mbt" && distT(u.x, u.y, f.x, f.y) < 3);
    if (blocker44) {
      const ba44 = angleTo(u.x, u.y, blocker44.x, blocker44.y);
      const side44 = Math.sin(((angleTo(u.x, u.y, goal[0], goal[1]) - ba44) / FULL) * 2 * Math.PI) > 0 ? 1 : -1;
      const rad44 = ((ba44 + side44 * (FULL / 4)) / FULL) * 2 * Math.PI;
      goal = [u.x + Math.cos(rad44) * FP * 4, u.y + Math.sin(rad44) * FP * 4]; arriveR = FP * 1;
    }
  }
  if (ffScout48) { goal = [ffScout48.holder.x, ffScout48.holder.y]; arriveR = FP * 7; }
  if (ctx.search48 && ctx.search48.unitId === u.id && !ffScout48) { goal = ctx.search48.goal; arriveR = FP * 3; }
  {
    const sPk48 = st(u);
    const armNearPk48 = o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc" || c.kind === "missile") && distT(u.x, u.y, c.x, c.y) <= 18) || ctx.memList.some(m => (m.kind === "mbt" || m.kind === "apc" || m.kind === "missile") && tickNow - m.last < 200 && distT(u.x, u.y, m.x, m.y) <= 18);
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
  if (goal && duty === "centre" && centre && centreOpen && !ffScout48 && tickNow > 1500) {
    const dC49 = dist(u.x, u.y, centre.x, centre.y);
    if (dC49 > centre.radius && dC49 <= centre.radius + FP * 4 && !o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc") && distT(u.x, u.y, c.x, c.y) <= 20)) { goal = [centre.x, centre.y]; arriveR = FP * 0.5; }
  }
  if (goal) moveToward(u, goal, arriveR, order, { friends });
  const navSteer = order.steer;
  scoutWeapons(u, order, ctx, tgtEff48);
  const taskOb = myFlankTask ? objectives[myFlankTask.idx] : null;
  const inArrival = taskOb && distT(u.x, u.y, taskOb.x, taskOb.y) <= taskOb.radius / FP + 8;
  const enemyMbtsInCentre = ctx.memList.filter(m => m.kind === "mbt" && tickNow - m.last < 200 && m.speed < 2500 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6).length;
  const enemyScoutsInCentre = ctx.memList.filter(m => m.kind === "scout" && tickNow - m.last < 200 && dist(m.x, m.y, centre.x, centre.y) <= centre.radius + FP * 6).length;
  const centreContesting = tickNow >= 600 && duty === "centre" && centre && enemyMbtsInCentre >= 2 && (enemyScoutsInCentre <= 1 || (tgt && tgt.hpFrac > FP * 0.3)) && !droneThreat && !missileThreat && ctx.mbtSupportNearCentre && tgt && tgt.kind !== "mbt" && tgt.kind !== "apc" && distT(u.x, u.y, centre.x, centre.y) <= centre.radius / FP + 4;
  const transitDrag = taskOb && !myFlankTask.arrivedAt && tgt && distT(tgt.x, tgt.y, taskOb.x, taskOb.y) > taskOb.radius / FP + 8;
  const closeKill33 = taskOb && st(u).closeKill33 && tickNow - st(u).closeKill33 <= 5 && tgt && (tgt.kind === "scout" || tgt.kind === "drone" || tgt.kind === "engineer") && distT(u.x, u.y, tgt.x, tgt.y) <= 18 && dist(tgt.x, tgt.y, taskOb.x, taskOb.y) <= taskOb.radius + FP * 2;
  if (fleeing || (inArrival && !closeKill33) || centreContesting || (transitDrag && tgt.kind !== "drone")) order.steer = navSteer;
}
function apcLogic(u, order, ctx) {
  const { o, centre, centreOpen, hpFrac, friends, mbt, focus } = ctx;
  const spec = R.units.apc;
  let goal = null, arriveR = FP * 1.0;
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
