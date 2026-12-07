// 中文列车 · 每一站共用的程序
// Shared by every station page: walking, path finding, speech bubbles, sound, passport,
// stamps and souvenirs, choices, title card, train, drawing and the main loop.
// Each station page loads its own data first (ATLAS, SRC_*, CLIPS, ITEMS, EXTRA, SCENE),
// then this file, then its own story (HOOK, tasks, cards, activities), then calls boot().
// A change here changes every station: test them all before uploading.
// ================= 中文列车 · shared station engine =================
// A station provides: SCENE (data) and, in its story file, HOOK (optional callbacks), WALK_ACTS,
// TASKS, CARDS, SAY, myVoice(), SOUV, and the story functions it calls.

const cv = document.getElementById('cv'), ctx = cv.getContext('2d');
const stage = document.getElementById('stage'), ui = document.getElementById('ui');
const W = SCENE.w, H = SCENE.h, ST = SCENE.story || {};
const KAI = '"KaiTi","Kaiti SC","STKaiti","BiauKai","AR PL UKai CN",serif';
const $ = id => document.getElementById(id);
const IMG = {}; for (const k in ITEMS) { IMG[k] = new Image(); IMG[k].src = ITEMS[k]; }
const later = (ms, fn) => setTimeout(fn, ms);
const IN_HUB = (() => { try { return window.parent !== window && !!window.parent.HUB; } catch (e) { return false; } })();
// a teacher can open a station at a chosen part (route map → 老师); standalone pages also take #jump=<part>
const JUMP = (() => {
  try { if (IN_HUB && window.parent.HUB.jump) { const j = window.parent.HUB.jump; window.parent.HUB.jump = null; return j; } } catch (e) {}
  const m = location.hash.match(/jump=(\w+)/); return m ? { id: m[1], zh: m[1] } : null;
})();

// ---------- progress saved in this browser ----------
const SAVE_KEY = 'yct-train-v1';
function loadSave() { try { return JSON.parse(localStorage.getItem(SAVE_KEY)) || {}; } catch (e) { return {}; } }
function writeSave(s) { try { localStorage.setItem(SAVE_KEY, JSON.stringify(s)); } catch (e) {} }
function patchSave(fn) { const s = loadSave(); fn(s); writeSave(s); return s; }

// ---------- depth: farther up the picture = smaller ----------
const depth = SCENE.depth || (y => y <= 600 ? 0.80 + 0.20 * Math.max(0, y - 350) / 250 : 1 + 0.08 * Math.min(1, (y - 600) / 400));

// ---------- walk grid (rebuilt when the station switches to another room) ----------
const CS = 12, GW = Math.ceil(W / CS), GH = Math.ceil(H / CS);
let WALK = SCENE.walk;
function inPoly(x, y, pts) {
  let c = false;
  for (let i = 0, j = pts.length - 1; i < pts.length; j = i++) {
    const [xi, yi] = pts[i], [xj, yj] = pts[j];
    if ((yi > y) !== (yj > y) && x < (xj - xi) * (y - yi) / (yj - yi) + xi) c = !c;
  }
  return c;
}
function staticWalk(x, y) {
  const w = WALK;
  if (!((w.rects || []).some(([a, b, c, d]) => x >= a && x <= c && y >= b && y <= d) || (w.polys || []).some(p => inPoly(x, y, p)))) return false;
  for (const [cx, cy, rx, ry] of (w.holes || [])) if (((x - cx) / rx) ** 2 + ((y - cy) / ry) ** 2 < 1) return false;
  for (const [a, b, c, d] of (w.blocks || [])) if (x >= a && x <= c && y >= b && y <= d) return false;
  return true;
}
const grid = new Uint8Array(GW * GH);
function buildGrid() { for (let gy = 0; gy < GH; gy++) for (let gx = 0; gx < GW; gx++) grid[gy * GW + gx] = staticWalk(gx * CS + CS / 2, gy * CS + CS / 2) ? 1 : 0; }
buildGrid();
// standing characters block the traveler; walking ones do not
function npcBlock(x, y) {
  for (const n of npcs) {
    if (!n.vis || n.route || n.noBlock) continue;
    const s = depth(n.y), rx = (n.pet ? 44 : 34) * s * (SCENE.blockScale || 1);
    if (((x - n.x) / rx) ** 2 + ((y - n.y) / (16 * s)) ** 2 < 1) return true;
  }
  return false;
}
function cellOK(gx, gy, dyn) {
  if (gx < 0 || gy < 0 || gx >= GW || gy >= GH || !grid[gy * GW + gx]) return false;
  return !dyn || !npcBlock(gx * CS + CS / 2, gy * CS + CS / 2);
}
const cellOf = (x, y) => [Math.floor(x / CS), Math.floor(y / CS)];
function walkable(x, y, dyn = true) { const [gx, gy] = cellOf(x, y); return cellOK(gx, gy, false) && (!dyn || !npcBlock(x, y)); }
function nearestCell(x, y, dyn) {
  const [sx, sy] = cellOf(x, y);
  for (let r = 0; r < 40; r++) {
    let best = null, bd = 1e9;
    for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) {
      if (Math.max(Math.abs(dx), Math.abs(dy)) !== r) continue;
      if (!cellOK(sx + dx, sy + dy, dyn)) continue;
      const d = dx * dx + dy * dy; if (d < bd) { bd = d; best = [sx + dx, sy + dy]; }
    }
    if (best) return best;
  }
  return null;
}
function astar(a, b, dyn) {
  const N = GW * GH, g = new Float32Array(N).fill(Infinity), from = new Int32Array(N).fill(-1), closed = new Uint8Array(N);
  const start = a[1] * GW + a[0], goal = b[1] * GW + b[0];
  const h = i => { const x = i % GW, y = (i / GW) | 0, dx = Math.abs(x - b[0]), dy = Math.abs(y - b[1]); return Math.max(dx, dy) + 0.414 * Math.min(dx, dy); };
  const open = [[h(start), start]]; g[start] = 0;
  while (open.length) {
    let bi = 0; for (let i = 1; i < open.length; i++) if (open[i][0] < open[bi][0]) bi = i;
    const cur = open.splice(bi, 1)[0][1];
    if (cur === goal) break;
    if (closed[cur]) continue; closed[cur] = 1;
    const cx = cur % GW, cy = (cur / GW) | 0;
    for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
      if (!dx && !dy) continue;
      const nx = cx + dx, ny = cy + dy;
      if (!cellOK(nx, ny, dyn)) continue;
      const ni = ny * GW + nx; if (closed[ni]) continue;
      if (dx && dy && (!cellOK(nx, cy, dyn) || !cellOK(cx, ny, dyn))) continue;
      const ng = g[cur] + (dx && dy ? 1.414 : 1);
      if (ng < g[ni]) { g[ni] = ng; from[ni] = cur; open.push([ng + h(ni), ni]); }
    }
  }
  if (from[goal] < 0 && goal !== start) return null;
  const path = []; for (let i = goal; i !== -1 && i !== start; i = from[i]) path.push(i);
  return path.reverse().map(i => ({ x: (i % GW) * CS + CS / 2, y: ((i / GW) | 0) * CS + CS / 2 }));
}
function lineClear(a, b, dyn) {
  const d = Math.hypot(b.x - a.x, b.y - a.y), n = Math.ceil(d / 5);
  for (let i = 1; i <= n; i++) { const t = i / n; if (!walkable(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, dyn)) return false; }
  return true;
}
function pathTo(from, to, dyn) {
  const s = nearestCell(from.x, from.y, dyn), g = nearestCell(to.x, to.y, dyn); if (!s || !g) return null;
  const raw = astar(s, g, dyn); if (!raw) return null;
  const out = []; let cur = from, i = 0;
  while (i < raw.length) { let j = raw.length - 1; while (j > i && !lineClear(cur, raw[j], dyn)) j--; out.push(raw[j]); cur = raw[j]; i = j + 1; }
  return out;
}

// ---------- state ----------
const sprite = n => ATLAS[n];
const save0 = loadSave();
const P = { x: SCENE.start.x, y: SCENE.start.y, dir: SCENE.start.dir, moving: false, t: 0, path: [], focus: null, who: save0.who || null, hidden: true, alpha: 0, hopT: 0, jumpT: 0 };
const TRN = SCENE.train || { x0: 69, y0: 168, scale: 1 };
const TR = { x0: TRN.x0, y0: TRN.y0, s: TRN.scale || 1, off: -2000, t: -1, dur: 4.2, moving: false, clack: 0, puffs: [], dir: 1 };
const keys = {}, got = new Set();
let time = 0, act = 'choose', busy = false;
const canMove = () => WALK_ACTS.includes(act) && !busy;
const npcs = SCENE.npcs.map(n => ({ ...n, home: { x: n.x, y: n.y }, dist: 0, vis: !n.hidden, alpha: n.hidden ? 0 : 1, route: null, hop: 0, waveT: 0, active: false, bub: null, replyBub: null, seq: 0, arrive: null }));
const npc = id => npcs.find(n => n.id === id);
const spots = (SCENE.spots || []).map(s => ({ ...s, active: false, bub: null }));
const doors = Object.fromEntries(Object.entries(SCENE.doors || {}).map(([k, d]) => [k, { ...d, o: 0, target: 0 }]));
const markers = [];
const CSC0 = SCENE.cometScale || 0.62;
let CSC = CSC0;   // HOOKs may shrink 星星 for a moment (C.size)
const C = { x: P.x - 80, y: P.y + 8, side: -1, face: -1, bub: null, bubT: 0, emit: 0, lift: 105 * depth(P.y), alpha: 0, slot: 0, hidden: true };
const hist = [], fx = [], glints = [], dust = [];
const gate = { passed: false, mistakes: 0, q: 0, stamp: null, stars: 0 };
let souvRevealed = false;
const H0 = () => (typeof HOOK === 'object' && HOOK) || {};

// ---------- sound ----------
let actx = null, soundOn = true, playing = [];
const buffers = {};
// the recordings are separate files: start downloading them as soon as the page opens, so 出发 stays quick
const clipBytes = {};
for (const [w, url] of Object.entries(CLIPS)) clipBytes[w] = fetch(url).then(r => (r.ok ? r.arrayBuffer() : null)).catch(() => null);
async function initAudio() {
  try { actx = new (window.AudioContext || window.webkitAudioContext)(); await actx.resume(); } catch (e) { actx = null; return; }
  await Promise.all(Object.entries(clipBytes).map(async ([w, p]) => {
    try {
      const data = await p;
      if (data) buffers[w] = await new Promise((res, rej) => actx.decodeAudioData(data.slice(0), res, rej));
    } catch (e) {}
  }));
}
function speak(words) {
  if (!actx || !soundOn || !words || !words.length) return;
  playing.forEach(src => { try { src.stop(); } catch (e) {} }); playing = [];
  let t = actx.currentTime + 0.03;
  for (const w of words) {
    const b = buffers[w]; if (!b) continue;
    const src = actx.createBufferSource(); src.buffer = b; src.connect(actx.destination);
    try { src.start(t); playing.push(src); } catch (e) {}
    t += b.duration - 0.06;
  }
}
function knockSound() {
  if (!actx || !soundOn) return;
  for (let i = 0; i < 3; i++) {
    const t = actx.currentTime + 0.05 + i * 0.2;
    const o = actx.createOscillator(), g = actx.createGain();
    o.type = 'sine'; o.frequency.setValueAtTime(150, t); o.frequency.exponentialRampToValueAtTime(55, t + 0.12);
    g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(0.8, t + 0.005); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.16);
    o.connect(g); g.connect(actx.destination); o.start(t); o.stop(t + 0.18);
  }
}
function tone(f, t, dur, type, gain, f2) {
  const o = actx.createOscillator(), g = actx.createGain();
  o.type = type || 'sine'; o.frequency.setValueAtTime(f, t); if (f2) o.frequency.exponentialRampToValueAtTime(f2, t + dur);
  g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(gain, t + 0.01); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
  o.connect(g); g.connect(actx.destination); o.start(t); o.stop(t + dur + 0.02);
}
let noiseBuf = null;
function noise(t, dur, gain, type, f1, f2, q) {
  if (!noiseBuf) { noiseBuf = actx.createBuffer(1, actx.sampleRate, actx.sampleRate); const d = noiseBuf.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1; }
  const src = actx.createBufferSource(), fl = actx.createBiquadFilter(), g = actx.createGain();
  src.buffer = noiseBuf; src.loop = true; fl.type = type; fl.Q.value = q || 1;
  fl.frequency.setValueAtTime(f1, t); if (f2) fl.frequency.exponentialRampToValueAtTime(f2, t + dur);
  g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(gain, t + 0.015); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
  src.connect(fl); fl.connect(g); g.connect(actx.destination); src.start(t); src.stop(t + dur + 0.05);
}
const sfxOK = () => actx && soundOn;
const NOTES = [523, 587, 659, 784, 880, 1047, 1175, 1319, 1568, 1760];
const SFX = {
  horn() { if (!sfxOK()) return; const t = actx.currentTime + 0.05; [[440, 554], [392, 494]].forEach(([a, b], i) => { const t0 = t + i * 0.42; tone(a, t0, 0.36, 'sawtooth', 0.05); tone(b, t0, 0.36, 'sawtooth', 0.05); }); },
  clack(k) { if (!sfxOK()) return; const t = actx.currentTime; noise(t, 0.035, 0.22 * k, 'bandpass', 1800, 0, 2); noise(t + 0.09, 0.035, 0.18 * k, 'bandpass', 1500, 0, 2); tone(70, t, 0.06, 'sine', 0.12 * k); },
  brake() { if (!sfxOK()) return; const t = actx.currentTime; noise(t, 1.1, 0.12, 'highpass', 2600); tone(2300, t, 0.6, 'sine', 0.018, 2100); },
  bell() { if (!sfxOK()) return; const t = actx.currentTime; [[659, 0], [523, 0.5]].forEach(([f, d]) => { tone(f, t + d, 0.9, 'sine', 0.12); tone(f * 2, t + d, 0.5, 'sine', 0.03); }); },
  ting(i) { if (!sfxOK()) return; const t = actx.currentTime; tone(NOTES[i] * 2, t, 0.25, 'sine', 0.05); },
  chime(i) {
    if (!sfxOK()) return; const t = actx.currentTime, f = NOTES[i];
    tone(f, t, 0.28, 'triangle', 0.16); tone(f * 1.5, t + 0.07, 0.28, 'triangle', 0.1); tone(f * 2, t + 0.14, 0.35, 'sine', 0.07);
    [2093, 2637, 3136].forEach((h, k) => tone(h, t + 0.05 + k * 0.05, 0.12, 'sine', 0.03));
  },
  boop() { if (!sfxOK()) return; const t = actx.currentTime; tone(330, t, 0.16, 'sine', 0.14, 240); tone(262, t + 0.16, 0.2, 'sine', 0.12, 180); },
  whoosh() { if (!sfxOK()) return; const t = actx.currentTime; noise(t, 0.7, 0.1, 'bandpass', 400, 3200, 1.5); for (let k = 0; k < 6; k++) tone(1568 + k * 260, t + 0.1 + k * 0.07, 0.12, 'sine', 0.025); },
  fanfare() { if (!sfxOK()) return; const t = actx.currentTime; [523, 659, 784, 1047].forEach((f, k) => tone(f, t + k * 0.12, 0.3, 'triangle', 0.13)); [523, 659, 784].forEach(f => tone(f, t + 0.5, 0.8, 'triangle', 0.07)); },
  step() { if (!sfxOK()) return; const t = actx.currentTime; noise(t, 0.05, 0.05 + Math.random() * 0.02, 'lowpass', 700 + Math.random() * 200); },
  door() { if (!sfxOK()) return; const t = actx.currentTime; noise(t, 0.35, 0.08, 'bandpass', 500, 260, 3); tone(880, t + 0.05, 0.4, 'sine', 0.05); tone(1320, t + 0.12, 0.5, 'sine', 0.04); },
};
function audioFor(say) { if (say.au) return say.au; const k = String(say.zh).replace(/[！!～~？?\s。，,]/g, ''); return CLIPS[k] ? [k] : null; }

// ---------- UI: words, bubbles, hints ----------
$('title').innerHTML = SCENE.title.zh + '<small>' + SCENE.title.en + '</small>';
function collect(w) {
  if (!w || got.has(w)) return;
  got.add(w);
  const t = document.createElement('div'); t.className = 'tw'; t.textContent = '+ ' + w;
  $('toast').appendChild(t); setTimeout(() => t.remove(), 1800);
}
function setHint(text) { const h = $('hint'); h.textContent = text; h.style.opacity = 1; h.classList.remove('flash'); void h.offsetWidth; h.classList.add('flash'); }
function hint(key) { setHint(ST.hints[key]); }
// every bubble is laid out each frame so it never sits on the traveler's head or on another bubble
const bubs = [];
function bubble(say, anchor, me, box) {
  const el = document.createElement('div'); el.className = 'bub' + (me ? ' me' : '');
  el.innerHTML = '<div class="zh">' + say.zh + '</div><div class="py">' + (say.py || '') + '</div><div class="en">' + (say.en || '') + '</div>';
  ui.appendChild(el);
  const b = { el, anchor, me: !!me, box: box || (me ? playerBox : null) }; bubs.push(b); layoutBubbles();
  speak(audioFor(say)); return b;
}
function drop(b) { if (!b) return; const i = bubs.indexOf(b); if (i >= 0) bubs.splice(i, 1); b.el.classList.add('out'); setTimeout(() => b.el.remove(), 220); }
function timed(b, ms) { setTimeout(() => drop(b), ms); return b; }
function personBox(name, x, y) { const f = sprite(name) || sprite('p_down_stand'), s = depth(y); return [x - f.w * s * 0.36, y - f.ay * s, x + f.w * s * 0.36, y]; }
const playerBox = () => personBox((P.who || 'p') + '_down_stand', P.x, P.y);
const overHead = () => { const b = playerBox(); return { x: P.x, y: b[1] - 8 }; };
// every bubble is placed each frame where it covers the fewest heads: above the speaker, slid sideways, beside or below
const rectHit = (a, b) => { const w = Math.min(a[2], b[2]) - Math.max(a[0], b[0]), h = Math.min(a[3], b[3]) - Math.max(a[1], b[1]); return w > 0 && h > 0 ? w * h : 0; };
function npcBox(n) { if (n.box) { const b = n.box(n); if (b) return b; } const f = sprite(n.idle) || sprite('p_down_stand'), s = depth(n.y), up = (n.lift || 0) * s; return [n.x - f.w * s * 0.38, n.y - up - f.ay * s, n.x + f.w * s * 0.38, n.y - up + (n.float ? (f.h - f.ay) * s : 0)]; }
function cometBox() { const s = depth(C.y), r = 64 * s * CSC, y = C.y - cometLift(s); return [C.x - r * 1.3, y - r * 1.1, C.x + r * 1.3, y + r * 0.7]; }
function sceneRect(el) { const r = el.getBoundingClientRect(), sr = stage.getBoundingClientRect(), k = W / Math.max(1, sr.width); return [(r.left - sr.left) * k, (r.top - sr.top) * k, (r.right - sr.left) * k, (r.bottom - sr.top) * k]; }
function layoutBubbles() {
  if (!bubs.length) return;
  const k = W / Math.max(1, stage.clientWidth), obs = [], placed = [];
  const people = [];
  if (!P.hidden) people.push(playerBox());
  for (const n of npcs) if (n.vis && n.alpha > 0.3) people.push(npcBox(n));
  if (!C.hidden && C.alpha > 0.3) people.push(cometBox());
  for (const q of (H0().extraHeads ? H0().extraHeads() : [])) people.push(q);
  for (const q of people) { const m = q[1] + (q[3] - q[1]) * 0.5; obs.push([q[0] - 6, q[1] - 10, q[2] + 6, m, 5]); obs.push([q[0], m, q[2], q[3], 1]); }
  if ($('choice').classList.contains('on')) obs.push([...sceneRect($('choice')), 6]);
  if ($('hint').style.opacity !== '0') obs.push([...sceneRect($('hint')), 2]);
  for (const b of bubs) {
    const w = b.el.offsetWidth * k, h = b.el.offsetHeight * k, tail = 16;
    const a = typeof b.anchor === 'function' ? b.anchor() : b.anchor;
    const bx = b.box ? b.box() : [a.x - 2, a.y, a.x + 2, a.y + 4];
    const cx = (bx[0] + bx[2]) / 2, top = bx[1];
    const cands = [
      ['up', cx, top - tail, 0], ['up', cx - w * 0.42, top - tail, 900], ['up', cx + w * 0.42, top - tail, 900],
      ['left', bx[0] - 14 - w / 2, top + h * 0.8, 2200], ['right', bx[2] + 14 + w / 2, top + h * 0.8, 2200],
      ['down', cx, bx[3] + tail + h, 4200],
    ];
    const scored = cands.map(([side, x0, yb, pref], i) => {
      const x = Math.min(Math.max(x0, w / 2 + 8), W - w / 2 - 8), r = [x - w / 2, yb - h, x + w / 2, yb];
      let sc = pref + Math.abs(x - x0) * 3;
      if (r[1] < 66) sc += (66 - r[1]) * w * 3;
      if (r[3] > H - 6) sc += (r[3] - H + 6) * w * 3;
      for (const o of obs) sc += rectHit(r, o) * o[4];
      for (const q of placed) sc += rectHit(r, q) * 8;
      return { i, side, x, yb, r, sc };
    });
    let best = scored.reduce((m, c) => (c.sc < m.sc ? c : m));
    if (b.pick != null && scored[b.pick].sc <= best.sc * 1.25 + 400) best = scored[b.pick];   // don't jump around
    b.pick = best.i; placed.push(best.r);
    const el = b.el, cls = 'bub' + (b.me ? ' me' : '') + ' t-' + best.side + (el.classList.contains('out') ? ' out' : '');
    if (el.className !== cls) el.className = cls;
    el.style.left = (best.x / W * 100) + '%'; el.style.top = (best.yb / H * 100) + '%';
    if (best.side === 'up' || best.side === 'down') el.style.setProperty('--tx', Math.max(12, Math.min(88, (cx - best.r[0]) / w * 100)) + '%');
    else el.style.setProperty('--ty', Math.max(18, Math.min(82, (top + (bx[3] - top) * 0.12 - best.r[1]) / h * 100)) + '%');
  }
}
function headOf(n) { const f = sprite(n.idle), s = depth(n.y); return { x: n.x, y: n.y - (n.lift || 0) * s - f.ay * s - 12 }; }
function cometLift(s) { return C.lift + Math.sin(time * 2.4) * 8 * s; }
function cometTop() { const s = depth(C.y); return { x: C.x, y: C.y - cometLift(s) - 64 * s * CSC - 8 }; }
function companionSay(say, ms) { drop(C.bub); C.bub = bubble(say, cometTop, false, cometBox); C.bubT = ms / 1000; }
const xx = (zh, en) => companionSay({ zh, py: '', en, au: [] }, 2600);
$('tPy').onclick = e => { stage.classList.toggle('no-py'); e.currentTarget.classList.toggle('off'); };
$('tEn').onclick = e => { stage.classList.toggle('no-en'); e.currentTarget.classList.toggle('off'); };
$('tSnd').onclick = e => { soundOn = !soundOn; e.currentTarget.classList.toggle('off', !soundOn); if (H0().sound) H0().sound(soundOn); };
$('tAgain').onclick = () => location.reload();
if (IN_HUB) { $('tMap').classList.add('show'); $('tMap').onclick = () => { try { window.parent.HUB.closeStation(); } catch (e) {} }; }

// ---------- characters walking ----------
function walkNpc(n, to, then, speed = 150) { const r = pathTo({ x: n.x, y: n.y }, to, false); n.route = r && r.length ? r : (Math.hypot(to.x - n.x, to.y - n.y) > 2 ? [to] : null); if (!n.route) { if (then) later(0, then); return; } n.arrive = then || null; n.speed = speed; n.seq++; drop(n.bub); n.bub = null; n.active = false; }
function emerge(n, at, to, then) { n.x = at.x; n.y = at.y; n.vis = true; n.alpha = 0; n.hold = true; setTimeout(() => { n.hold = false; walkNpc(n, to, then); }, 450); }
function addMarker(p) { const m = { ...p, on: true }; markers.push(m); return m; }
function npcSay(n, say, ms) { drop(n.bub); const h = headOf(n); n.bub = bubble(say, { x: h.x, y: h.y }, false, () => npcBox(n)); n.waveT = 2; if (ms) { const b = n.bub; later(ms, () => { if (n.bub === b) { drop(b); n.bub = null; } }); } return n.bub; }

// ---------- tasks, word cards, modal panels ----------
const tasksDone = new Set(), cardsGot = [];
function updateHud() { $('passDots').innerHTML = TASKS.map(t => tasksDone.has(t.id) ? '<i class="on">●</i>' : '<i>○</i>').join(''); }
function finishTask(id) {
  if (tasksDone.has(id)) return;
  tasksDone.add(id); updateHud(); SFX.bell();
  const t = TASKS.find(q => q.id === id), el = document.createElement('div'); el.className = 'tw done';
  el.textContent = '✓ ' + t.zh; $('toast').appendChild(el); setTimeout(() => el.remove(), 2600);
}
function tianzi(ch, py, small) { return '<div class="tz' + (small ? ' sm' : '') + '"><div class="tzpy">' + py + '</div><div class="tzbox">' + ch + '</div></div>'; }
function cardHTML(id, big) {
  const c = CARDS[id];
  if (c.numbers) return '<div class="wc nums">' + SCENE.numbers.map(n => '<button class="nbtn" data-au="tb:' + n.zh + '">' + tianzi(n.zh, n.py, true) + '<img class="ico" style="height:max(30px,3.6cqw);display:block;margin:.2cqw auto 0" src="' + ITEMS['h' + n.n] + '" alt=""><b>' + n.n + '</b></button>').join('') + '</div>';
  let h = '<div class="wc' + (big ? ' big' : '') + '"><div class="chars">';
  c.chars.forEach(([ch, py, en, au], i) => { h += (i && c.chars[0][2] ? '<span class="plus">+</span>' : '') + '<button class="cbox" data-au="' + (au || c.au[0]) + '">' + tianzi(ch, py) + (en ? '<div class="cen">' + en + '</div>' : '') + '</button>'; });
  h += '</div>';
  if (c.chars[0][2]) h += '<div class="eq">= <b>' + c.word + '</b> ' + c.py + ' · ' + c.en + '</div>';
  else h += '<div class="eq"><b>' + c.en + '</b></div>';
  if (c.ex) h += '<div class="eq ex">' + c.ex.zh + '<small>' + c.ex.py + ' · ' + c.ex.en + '</small></div>';
  return h + '<button class="pill play" data-au="' + c.au.concat(c.exAu || []).join(',') + '">🔊 听一听 · Listen</button></div>';
}
function wireAudio(root) { root.querySelectorAll('[data-au]').forEach(b => b.addEventListener('click', e => { e.stopPropagation(); speak(b.dataset.au.split(',')); b.classList.remove('bump'); void b.offsetWidth; b.classList.add('bump'); })); }
function openModal(html, cls) {
  const m = $('modal'); $('sheet').className = 'sheet ' + (cls || ''); $('sheet').innerHTML = html;
  m.classList.add('on'); busy = true; P.path = []; wireAudio($('sheet')); return $('sheet');
}
function closeModal() { $('modal').classList.remove('on'); busy = false; }
function unlockCard(id, then) {
  if (cardsGot.includes(id)) { if (then) then(); return; }
  cardsGot.push(id);
  const c = CARDS[id];
  const s = openModal('<div class="ct">新词卡 · New word card</div>' + cardHTML(id, true) + '<button class="pill go" id="keep">收进护照 · Keep it</button>', 'card');
  later(350, () => speak(c.numbers ? [] : c.au.concat(c.after || [])));
  s.querySelector('#keep').onclick = () => { SFX.ting(6); closeModal(); flyToPassport(); if (then) later(500, then); };
}
function flyToPassport() { const f = document.createElement('div'); f.className = 'flycard'; f.textContent = '🎴'; ui.appendChild(f); later(700, () => f.remove()); }
function stampHTML(stars, date, anim) {
  return '<div class="stamp' + (anim ? ' thunk' : '') + '"><div class="s1">' + SCENE.stamp.zh + '</div><div class="s2">' + SCENE.stamp.en + '</div><div class="s3">' + '★'.repeat(stars) + '</div><div class="s4">' + date + '</div></div>';
}
function showPassport(onClose) {
  const st = gate.stamp;
  let tasks = TASKS.map(t => '<li class="' + (tasksDone.has(t.id) ? 'ok' : '') + '"><span>' + (tasksDone.has(t.id) ? '✓' : '○') + '</span>' + t.zh + '<small>' + t.en + '</small></li>').join('');
  tasks += '<li class="' + (gate.passed ? 'ok' : '') + '"><span>' + (gate.passed ? '✓' : '○') + '</span>检票口挑战<small>Ticket gate challenge</small></li>';
  const stamp = '<div class="stampwrap">' + (st ? stampHTML(st.stars, st.date) : '<div class="stampslot">盖章处<br><small>Stamp here</small></div>') + '</div>';
  const cards = Object.keys(CARDS).map(id => cardsGot.includes(id)
    ? '<button class="mini" data-card="' + id + '"><b>' + CARDS[id].word + '</b><small>' + CARDS[id].py + '</small></button>'
    : '<div class="mini lock">？</div>').join('');
  const souv = souvRevealed
    ? '<button class="souvmini" id="souvOpen"><canvas width="96" height="72"></canvas><small>' + SOUV.zh + '</small></button>'
    : '<div class="souvmini lock"><b>？</b><small>？？？</small></div>';
  const extra = (H0().passportExtra && H0().passportExtra()) || '';
  const s = openModal('<div class="pphead"><img src="' + ITEMS.passport + '" alt="">旅行护照 · Travel passport</div><div class="pp"><div class="page"><div class="pt">' + SCENE.title.zh + '<small>' + SCENE.title.en + '</small></div>' + extra + '<ul class="tasks">' + tasks + '</ul>' + stamp + '</div>' +
    '<div class="page"><div class="pt">我的词卡<small>My word cards</small></div><div class="minis">' + cards + '</div><div class="pt sm">纪念品<small>Souvenirs</small></div>' + souv + '</div></div>' +
    '<button class="pill" id="ppClose">关上护照 · Close</button>', 'passport');
  s.querySelectorAll('[data-card]').forEach(b => b.onclick = () => {
    const id = b.dataset.card, box = openModal(cardHTML(id, true) + '<button class="pill" id="back">返回 · Back</button>', 'card');
    if (!CARDS[id].numbers) speak(CARDS[id].au);
    box.querySelector('#back').onclick = () => showPassport(onClose);
  });
  const so = s.querySelector('#souvOpen');
  if (so) { drawSouvenir(so.querySelector('canvas')); so.onclick = () => showSouvenir(() => showPassport(onClose), true); }
  s.querySelector('#ppClose').onclick = () => { closeModal(); if (onClose) onClose(); };
}
$('pass').onclick = () => { if (!busy && act !== 'choose') showPassport(); };
$('pass').querySelector('.ico').src = ITEMS.passport;

// ---------- choosing what to say ----------
let choiceOpen = false;
function askChoice(prompt, options, onRight, onWrong) {
  choiceOpen = true; busy = true; P.path = [];
  const box = $('choice');
  box.innerHTML = '<div class="cq">' + prompt.zh + '<small>' + prompt.en + '</small></div><div class="opts">' +
    options.map((o, i) => '<button class="opt" data-i="' + i + '"><span class="zh">' + o.zh + '</span><span class="py">' + o.py + '</span><span class="en">' + o.en + '</span></button>').join('') + '</div>';
  box.classList.add('on');
  box.querySelectorAll('.opt').forEach(b => b.onclick = () => {
    const o = options[+b.dataset.i];
    if (o.ok) { SFX.chime(4); box.classList.remove('on'); choiceOpen = false; busy = false; onRight(o); }
    else { SFX.boop(); b.classList.remove('shake'); void b.offsetWidth; b.classList.add('shake'); if (onWrong) onWrong(o); }
  });
}
const opt = (k, ok) => ({ ...SAY[k], ok: !!ok, key: k });
function iSay(k, ms) { const s = typeof k === 'string' ? SAY[k] : k; const b = bubble({ ...s, au: s.au || [myVoice(k)] }, overHead, true); timed(b, ms || 2200); sayAloud(s); return b; }
function sayAloud(s) {
  const el = $('aloud'); el.innerHTML = '🗣️ 大声说 · Say it out loud: <b>' + s.zh + '</b>';
  el.classList.remove('on'); void el.offsetWidth; el.classList.add('on');
}

// ---------- stamp, souvenir ----------
function stampPassport(stars, then) {
  const d = new Date(), date = d.getFullYear() + '.' + (d.getMonth() + 1) + '.' + d.getDate();
  gate.stamp = { stars, date };
  patchSave(s => { s.stamps = s.stamps || {}; const k = 's' + SCENE.id; s.stamps[k] = { stars: Math.max(stars, (s.stamps[k] || {}).stars || 0), date }; });
  showPassport(then);
  const wrap = $('sheet').querySelector('.stampwrap');
  if (wrap) wrap.innerHTML = stampHTML(stars, date, true) + '<img class="stamper" src="' + ITEMS.stamp + '" alt="">';
  later(470, () => { SFX.clack(1); }); later(700, SFX.bell);
}
function drawSouvenir(c) {
  const g = c.getContext('2d'), im = IMG[SOUV.img]; g.clearRect(0, 0, c.width, c.height);
  if (!im || !im.width) return;
  g.imageSmoothingEnabled = false; const sc = Math.min(c.width / im.width, c.height / im.height);
  g.drawImage(im, (c.width - im.width * sc) / 2, (c.height - im.height * sc) / 2, im.width * sc, im.height * sc);
}
function showSouvenir(then, review) {
  const s = openModal('<div class="ct">' + (review ? '纪念品' : '获得纪念品！') + '<small>' + (review ? 'Souvenir' : 'You got a souvenir!') + '</small></div>' +
    '<div class="souv' + (review ? '' : ' flip') + '"><canvas width="240" height="180"></canvas><div class="sz">' + SOUV.zh + '</div><div class="se">' + SOUV.en + '</div><div class="sp2">' + SOUV.place + '</div>' +
    '<p class="zhp">' + SOUV.tzh + '</p><p class="enp">' + SOUV.ten + '</p></div><button class="pill go" id="souvOk">' + (review ? '返回 · Back' : '放进纪念品架 · Keep it!') + '</button>', 'souvenir');
  drawSouvenir(s.querySelector('canvas'));
  if (!review) { souvRevealed = true; SFX.fanfare(); patchSave(v => { v.souvenirs = v.souvenirs || []; const k = 's' + SCENE.id; if (!v.souvenirs.includes(k)) v.souvenirs.push(k); }); }
  s.querySelector('#souvOk').onclick = () => { closeModal(); if (then) then(); };
}

// ---------- train ----------
function trainW() { return (trainImg.width || 713) * TR.s; }
function trainH() { return (trainImg.height || 175) * TR.s; }
function startTrain() { TR.t = 0; TR.moving = true; TR.dir = 1; TR.dur = 4.2; SFX.horn(); const c = npc('conductor'); if (c) c.waveT = 3.5; }
function parkTrain() {   // skip the arrival: train at the platform, traveler and 星星 already out
  TR.t = -1; TR.moving = false; TR.off = 0;
  P.hidden = false; P.alpha = 1; P.x = SCENE.start.x; P.y = SCENE.start.y; P.dir = 'down'; hist.length = 0;
  C.hidden = false; C.alpha = 1; C.x = P.x - 70; C.y = P.y + 8; C.lift = 105 * depth(P.y);
}
function leaveTrain() { TR.t = 0; TR.dir = -1; TR.moving = true; TR.dur = 4.5; }
function stationFinished() {
  act = 'done';
  patchSave(s => { s.next = Math.max(s.next || 1, SCENE.id + 1); });
  if (IN_HUB) { try { window.parent.HUB.stationDone(SCENE.id, gate.stars); return; } catch (e) {} }
  $('ldT').textContent = SCENE.title.zh + ' 完成！'; $('ldS').textContent = SCENE.title.en + ' complete!';
  $('localdone').classList.add('on');
}
$('ldAgain').onclick = () => location.reload();
$('ldPass').onclick = () => showPassport();

// ---------- moving between rooms (platform → plaza, street → teahouse) ----------
function fadeTo(fn, then) {
  busy = true; P.path = []; $('fade').classList.add('on');
  later(480, () => { fn(); hist.length = 0; later(120, () => { $('fade').classList.remove('on'); later(450, () => { busy = false; if (then) then(); }); }); });
}

// ---------- input ----------
function toScene(e) { const r = cv.getBoundingClientRect(); return { x: (e.clientX - r.left) * W / r.width, y: (e.clientY - r.top) * H / r.height }; }
function goTo(x, y) { const p = pathTo({ x: P.x, y: P.y }, { x, y }, true) || pathTo({ x: P.x, y: P.y }, { x, y }, false); if (p) { P.path = p; P.ghost = true; } }
cv.addEventListener('pointerdown', e => {
  const p = toScene(e);
  if (H0().tap && H0().tap(p)) return;
  if (!canMove()) return;
  for (const n of npcs) {
    if (!n.vis || n.noTap) continue;
    const f = sprite(n.idle), s = depth(n.y);
    if (Math.abs(p.x - n.x) < f.w * s * 0.5 && p.y < n.y + 10 && p.y > n.y - f.h * s) { P.focus = n; goTo(n.x + (P.x < n.x ? -85 : 85) * s, n.y + 36 * s); return; }
  }
  P.focus = null; goTo(p.x, p.y);
});
addEventListener('keydown', e => { if (!canMove()) return; const k = e.key.toLowerCase(); if (['arrowup', 'arrowdown', 'arrowleft', 'arrowright', 'w', 'a', 's', 'd'].includes(k)) { keys[k] = true; P.path = []; P.focus = null; e.preventDefault(); } });
addEventListener('keyup', e => { keys[e.key.toLowerCase()] = false; });
addEventListener('blur', () => { for (const k in keys) keys[k] = false; });

// ---------- update ----------
function step(dt) {
  const HK = H0();
  if (TR.moving && TR.t >= 0) {
    TR.t += dt;
    const q = Math.min(1, TR.t / TR.dur), prev = TR.off, span = TR.x0 + trainW();
    TR.off = TR.dir > 0 ? -(span + 60) * Math.pow(1 - q, 3) : -(span + 330) * q * q;
    const v = Math.abs(TR.off - prev) / Math.max(dt, 1e-3);
    TR.clack += Math.abs(TR.off - prev); if (TR.clack > 78 * TR.s) { TR.clack = 0; SFX.clack(Math.min(1, 0.35 + v / 400)); }
    const py = TR.y0 + trainH() - 13 * TR.s;
    if (v > 60 && Math.random() < dt * 30) TR.puffs.push(TR.dir > 0 ? { x: TR.x0 + TR.off + 4, y: py + Math.random() * 8, t: 0, vx: -20 - Math.random() * 30 } : { x: TR.x0 + TR.off + trainW() - 13, y: py + Math.random() * 8, t: 0, vx: 20 + Math.random() * 30 });
    if (q >= 1) { TR.moving = false; if (TR.dir > 0) { TR.off = 0; (HK.trainStopped || trainStopped)(); } else (HK.trainGone || stationFinished)(); }
  }
  for (let i = TR.puffs.length - 1; i >= 0; i--) { const u = TR.puffs[i]; u.t += dt; u.x += u.vx * dt; u.y -= 10 * dt; if (u.t > 0.7) TR.puffs.splice(i, 1); }
  if (P.hopT > 0) P.hopT = Math.max(0, P.hopT - dt);
  if (!P.hidden && P.alpha < 1 && act !== 'board') P.alpha = Math.min(1, P.alpha + dt * 4);
  if (act === 'board' && !P.hidden) P.alpha = Math.max(0, P.alpha - dt * 1.1);
  if (P.jumpT > 0) P.jumpT = Math.max(0, P.jumpT - dt);
  // traveler
  let vx = 0, vy = 0;
  const kx = (keys.arrowright || keys.d ? 1 : 0) - (keys.arrowleft || keys.a ? 1 : 0);
  const ky = (keys.arrowdown || keys.s ? 1 : 0) - (keys.arrowup || keys.w ? 1 : 0);
  const sp = 250 * depth(P.y) * (SCENE.speed || 1);
  if (canMove()) {
    if (kx || ky) { const l = Math.hypot(kx, ky); vx = kx / l * sp; vy = ky / l * sp; }
    else if (P.path.length) {
      const t = P.path[0], dx = t.x - P.x, dy = t.y - P.y, d = Math.hypot(dx, dy);
      if (d < 4) P.path.shift(); else { vx = dx / d * sp; vy = dy / d * sp; }
    }
  }
  if (vx || vy) {
    const nx = P.x + vx * dt, ny = P.y + vy * dt;
    const dyn = !(P.path.length && !(kx || ky));
    if (walkable(nx, ny, dyn)) { P.x = nx; P.y = ny; }
    else if (walkable(nx, P.y, dyn)) P.x = nx;
    else if (walkable(P.x, ny, dyn)) P.y = ny;
    else P.path = [];
    P.dir = Math.abs(vx) > Math.abs(vy) ? (vx < 0 ? 'left' : 'right') : (vy < 0 ? 'up' : 'down');
    P.moving = true; P.t += dt;
  } else { P.moving = false; P.t = 0; }

  // characters
  for (const n of npcs) {
    if (n.vis && n.alpha < 1) n.alpha = Math.min(1, n.alpha + dt * 2.5);
    if (n.route) {
      n.hop += dt;
      const t = n.route[0], dx = t.x - n.x, dy = t.y - n.y, d = Math.hypot(dx, dy), v = (n.speed || 150) * depth(n.y) * dt;
      if (d <= v) { n.x = t.x; n.y = t.y; n.route.shift(); if (!n.route.length) { n.route = null; n.hop = 0; const cb = n.arrive; n.arrive = null; if (cb) cb(); } }
      else { n.x += dx / d * v; n.y += dy / d * v; }
      if (!n.pet && !n.float) {
        const stride = 48 * depth(n.y), before = Math.floor(n.dist / stride);
        n.dist += Math.min(d, v);
        if (Math.floor(n.dist / stride) !== before) { SFX.step(); dust.push({ x: n.x + (before % 2 ? 9 : -9) * depth(n.y), y: n.y - 2, t: 0 }); }
      }
    }
    if (n.waveT > 0) n.waveT -= dt;
  }
  // the nearest standing character reacts (only one at a time); frozen while a panel is open
  if (canMove()) {
    let talk = null, td = 105 * (SCENE.talkScale || 1);
    const canTalk = n => n.vis && !n.route && !n.hold && !n.mute && !n.dancing && n.alpha >= 1 && !n.noTalk;
    for (const n of npcs) { if (!canTalk(n)) continue; const s = depth(n.y), d = Math.hypot((P.x - n.x) / s, (P.y - n.y) * 1.6 / s); if (d < td) { td = d; talk = n; } }
    if (P.focus && canTalk(P.focus)) { const n = P.focus, s = depth(n.y); if (Math.hypot((P.x - n.x) / s, (P.y - n.y) * 1.6 / s) < 150 * (SCENE.talkScale || 1)) talk = n; }
    for (const n of npcs) {
      if (n === talk && !n.active) { n.active = true; n.side = P.x < n.x ? -1 : 1; (HK.near || onNear)(n); }
      else if (n !== talk && n.active) { n.active = false; drop(n.bub); n.bub = null; }
    }
  }
  if (canMove() && Math.random() < dt / 4) { const n = npcs[(Math.random() * npcs.length) | 0]; if (n && n.vis && !n.active && n.waveT <= 0 && !n.route && !n.noWave) n.waveT = 1.4; }
  for (const s of spots) {
    const near = canMove() && s.near(P);
    if (near && !s.active) { s.active = true; s.bub = bubble(s.say, { x: s.x, y: s.y }); }
    else if (!near && s.active) { s.active = false; drop(s.bub); s.bub = null; }
  }
  // story markers
  for (const m of markers) {
    if (!m.on || m.passive) continue;
    if (Math.hypot(P.x - m.x, (P.y - m.y) * 1.4) < (m.r || 46) * depth(m.y)) { m.on = false; if (HK.marker) HK.marker(m); }
  }
  for (const d of Object.values(doors)) d.o += (d.target - d.o) * Math.min(1, dt * 4);

  // 星星 floats behind the traveler and keeps off people
  hist.push({ x: P.x, y: P.y }); if (hist.length > 60) hist.shift();
  const tr = hist[Math.max(0, hist.length - 24)];
  if (P.dir === 'left') C.side = 1; else if (P.dir === 'right') C.side = -1;
  const cs = depth(tr.y), ox = C.x, k = Math.min(1, dt * 3.2);
  const slots = [[1, 105], [1, 175], [-1, 105], [1.7, 105], [-1.7, 105], [1, 245], [0, 260]];
  const people = npcs.filter(n => n.vis).map(n => personBox(n.idle, n.x, n.y)).concat([playerBox()]);
  const free = i => { const [m, L] = slots[i], bx = tr.x + C.side * m * 80 * cs, by = tr.y + 8 - L * cs, r = 64 * cs * CSC; return !people.some(q => bx + r > q[0] && bx - r < q[2] && by + r > q[1] && by - r < q[3]); };
  let slot = free(0) ? 0 : (free(C.slot) ? C.slot : -1);
  if (slot < 0) for (let i = 1; i < slots.length; i++) if (free(i)) { slot = i; break; }
  const none = slot < 0; if (none) slot = 0;
  C.slot = slot;
  const [sm, sl] = slots[slot];
  const cr = 64 * depth(C.y) * CSC, cby = C.y - C.lift;
  const covering = people.some(q => C.x + cr > q[0] && C.x - cr < q[2] && cby + cr > q[1] && cby - cr < q[3]);
  const k2 = covering ? Math.min(1, dt * 6) : k;
  C.x += (tr.x + C.side * sm * 80 * cs - C.x) * k2; C.y += (tr.y + 8 - C.y) * k2; C.lift += (sl * cs - C.lift) * k2;
  C.alpha += ((none || covering ? 0.4 : 1) - C.alpha) * Math.min(1, dt * 10);
  if (C.boarding) { const bx = (SCENE.boardAt || SCENE.start).x; C.x += (bx - C.x) * Math.min(1, dt * 3); C.lift += (150 * cs - C.lift) * Math.min(1, dt * 3); C.alpha = Math.max(0, C.alpha - dt * 1.4); }
  const cvx = (C.x - ox) / Math.max(dt, 1e-3);
  if (cvx > 15) C.face = -1; else if (cvx < -15) C.face = 1; else C.face = C.x < P.x ? -1 : 1;
  C.emit -= dt;
  if (Math.abs(cvx) > 15 && C.emit <= 0) { C.emit = 0.07; const s3 = depth(C.y); glints.push({ x: C.x + C.face * (40 + Math.random() * 60) * s3 * CSC, y: C.y - cometLift(s3) - (20 + Math.random() * 50) * s3 * CSC, t: 0 }); }
  if (C.bub) { C.bubT -= dt; if (C.bubT <= 0) { drop(C.bub); C.bub = null; } }
  for (let i = glints.length - 1; i >= 0; i--) { glints[i].t += dt; if (glints[i].t > 0.6) glints.splice(i, 1); }

  if (HK.step) HK.step(dt);
  for (let i = fx.length - 1; i >= 0; i--) { fx[i].t += dt; if (fx[i].t > fx[i].dur) fx.splice(i, 1); }
  for (let i = dust.length - 1; i >= 0; i--) { dust[i].t += dt; if (dust[i].t > 0.45) dust.splice(i, 1); }
  layoutBubbles();
}

// ---------- draw ----------
const bg = new Image(), atlasImg = new Image(), trainImg = new Image();
let bgLayer = null;
function buildBg(src) {
  bgLayer = document.createElement('canvas'); bgLayer.width = W; bgLayer.height = H;
  const b = bgLayer.getContext('2d'); b.drawImage(src || bg, 0, 0, W, H);
  b.textAlign = 'center'; b.textBaseline = 'middle';
  if (H0().decorateBg) H0().decorateBg(b);
}
function fitText(b, txt, size, maxW, bold) { const fam = bold ? KAI : 'system-ui,sans-serif', pre = bold ? 'bold ' : ''; b.font = pre + size + 'px ' + fam; const w = b.measureText(txt).width; if (w > maxW) b.font = pre + Math.floor(size * maxW / w) + 'px ' + fam; }
function drawSprite(name, x, y, s, alpha) {
  const f = sprite(name); if (!f) return;
  ctx.globalAlpha = alpha == null ? 1 : alpha;
  ctx.drawImage(atlasImg, f.x, f.y, f.w, f.h, x - f.ax * s, y - f.ay * s, f.w * s, f.h * s);
  ctx.globalAlpha = 1;
}
// stepping for characters without walk frames: body bobs and sways, the two feet take turns lifting
function drawWalker(n, name, s) {
  const f = sprite(name), legH = Math.round(f.ay * (n.id === 'teacher' ? 0.12 : 0.2)), upH = f.ay - legH;
  const ph = n.dist / (30 * s) * Math.PI, sw = Math.sin(ph);
  const liftL = Math.max(0, sw) * 7 * s, liftR = Math.max(0, -sw) * 7 * s, bob = Math.abs(sw) * 3 * s;
  const x = n.x, y = n.y, lTop = y - legH * s - bob, rw = f.w - f.ax;
  ctx.globalAlpha = n.alpha;
  ctx.drawImage(atlasImg, f.x, f.y + upH, f.ax, legH, x - f.ax * s, lTop, f.ax * s, (y - liftL) - lTop);
  ctx.drawImage(atlasImg, f.x + f.ax, f.y + upH, rw, legH, x, lTop, rw * s, (y - liftR) - lTop);
  ctx.save(); ctx.translate(x, lTop + 1); ctx.rotate(sw * 0.035);
  ctx.drawImage(atlasImg, f.x, f.y, f.w, upH, -f.ax * s, -upH * s, f.w * s, upH * s);
  ctx.restore(); ctx.globalAlpha = 1;
}
function shadow(x, y, s, w, a) { ctx.fillStyle = 'rgba(60,40,30,' + (0.2 * (a == null ? 1 : a)) + ')'; ctx.beginPath(); ctx.ellipse(x, y - 2 * s, w * s, 10 * s, 0, 0, Math.PI * 2); ctx.fill(); }
function archPath(d) { const r = (d.x1 - d.x0) / 2; ctx.beginPath(); ctx.moveTo(d.x0, d.y1); ctx.lineTo(d.x0, d.y0 + r); ctx.arc(d.x0 + r, d.y0 + r, r, Math.PI, 0); ctx.lineTo(d.x1, d.y1); ctx.closePath(); }
function drawDoor(d) {
  if (d.o < 0.01) return;
  const w = d.x1 - d.x0, h = d.y1 - d.y0, k = 1 - 0.85 * d.o;
  ctx.save(); archPath(d); ctx.clip();
  const gr = ctx.createLinearGradient(0, d.y0, 0, d.y1); gr.addColorStop(0, '#3a2418'); gr.addColorStop(1, '#e9b064');
  ctx.fillStyle = gr; ctx.fillRect(d.x0, d.y0, w, h);
  const panel = (sx, sw, dx, dw) => { ctx.drawImage(bg, sx, d.y0, sw, h, dx, d.y0, dw, h); ctx.fillStyle = 'rgba(40,20,10,' + (0.3 * d.o) + ')'; ctx.fillRect(dx, d.y0, dw, h); };
  if (d.hinge === 'left') panel(d.x0, w, d.x0, w * k);
  else if (d.hinge === 'right') panel(d.x0, w, d.x1 - w * k, w * k);
  else { const hw = w / 2; panel(d.x0, hw, d.x0, hw * k); panel(d.x0 + hw, hw, d.x1 - hw * k, hw * k); }
  ctx.restore();
}
function drawComet() {
  CSC = CSC0 * (C.size || 1);
  const s = depth(C.y), sc = s * CSC, f = sprite('comet'), x = C.x, y = C.y - cometLift(s);
  if (!C.noShadow) { ctx.fillStyle = 'rgba(60,40,30,.13)'; ctx.beginPath(); ctx.ellipse(C.x, C.y - 2, 26 * s, 8 * s, 0, 0, Math.PI * 2); ctx.fill(); }
  ctx.save(); ctx.globalAlpha = C.alpha; ctx.translate(x, y); ctx.scale(C.face, 1);
  ctx.drawImage(atlasImg, f.x, f.y, f.w, f.h, -f.ax * sc, -f.ay * sc, f.w * sc, f.h * sc);
  ctx.restore();
}
function drawMarker(m) {
  if (!m.on) return;
  const s = depth(m.y), p = 0.5 + 0.5 * Math.sin(time * 5);
  ctx.strokeStyle = 'rgba(255,216,74,' + (0.6 + 0.4 * p) + ')'; ctx.lineWidth = 5;
  ctx.fillStyle = 'rgba(255,216,74,' + (0.18 + 0.12 * p) + ')';
  ctx.beginPath(); ctx.ellipse(m.x, m.y, (40 + 8 * p) * s, (15 + 3 * p) * s, 0, 0, Math.PI * 2); ctx.fill(); ctx.stroke();
  const ay = m.y - (80 + 12 * Math.sin(time * 4)) * s;
  ctx.fillStyle = '#ffd84a'; ctx.strokeStyle = '#7a4b22'; ctx.lineWidth = 4;
  ctx.beginPath(); ctx.moveTo(m.x - 22 * s, ay - 26 * s); ctx.lineTo(m.x + 22 * s, ay - 26 * s); ctx.lineTo(m.x, ay + 6 * s); ctx.closePath(); ctx.fill(); ctx.stroke();
}
function glint(x, y, r, a, col) { ctx.fillStyle = col.replace('A', a); ctx.fillRect(x - r / 4, y - r, r / 2, r * 2); ctx.fillRect(x - r, y - r / 4, r * 2, r / 2); }
const PET_COLS = SCENE.petalColors || ['#f9c6d8', '#f3a2c0'];
const petals = (SCENE.petalZones || []).length ? Array.from({ length: SCENE.petalCount || 22 }, () => newPetal(true)) : [];
function newPetal(any) {
  const z = SCENE.petalZones[(Math.random() * SCENE.petalZones.length) | 0];
  return { x: z[0] + Math.random() * (z[2] - z[0]), y: any ? z[1] + Math.random() * (H - z[1]) : z[1] + Math.random() * (z[3] - z[1]), vx: 18 + Math.random() * 26, vy: 30 + Math.random() * 30, ph: Math.random() * 6, c: PET_COLS[(Math.random() * PET_COLS.length) | 0] };
}
function tickPetals(dt) { petals.forEach((p, i) => { p.x += (p.vx + 20 * Math.sin(time * 1.3 + p.ph)) * dt; p.y += p.vy * dt; if (p.y > H || p.x > W) petals[i] = newPetal(false); }); }
function npcFrame(n, s) {
  let name = n.idle;
  if (n.pet) name = Math.floor(time / 0.7 + n.x) % 2 ? n.idle : n.wave;
  if (n.route && n.pet) name = Math.floor(n.hop / 0.15) % 2 ? n.idle : n.wave;
  if (n.waveT > 0) name = n.pet ? n.wave : (Math.floor(n.waveT / 0.22) % 2 ? n.wave : n.idle);
  return name;
}
function draw() {
  const HK = H0();
  ctx.drawImage(bgLayer, 0, 0);
  if (HK.drawUnderTrain) HK.drawUnderTrain();
  if (trainImg.complete && trainImg.width && TR.x0 + TR.off + trainW() > 0 && !SCENE.noTrain) {
    const jig = TR.moving && TR.t > 0 ? Math.round(Math.sin(time * 40)) : 0;
    ctx.drawImage(trainImg, TR.x0 + TR.off, TR.y0 + jig, trainW(), trainH());
  }
  for (const u of TR.puffs) { const a = 1 - u.t / 0.7; ctx.fillStyle = 'rgba(235,225,210,' + (0.55 * a) + ')'; ctx.beginPath(); ctx.arc(u.x, u.y, (5 + u.t * 14) * TR.s, 0, Math.PI * 2); ctx.fill(); }
  for (const d of Object.values(doors)) drawDoor(d);
  (SCENE.sparkles || []).forEach(([x, y], i) => { const a = Math.max(0, Math.sin(time * 2.2 + i * 1.7)); if (a >= .15) glint(x, y, 12, a.toFixed(2), 'rgba(255,255,255,A)'); });
  if (HK.drawBack) HK.drawBack();
  markers.forEach(drawMarker);
  const list = [];
  for (const n of npcs) if (n.vis) list.push({ y: n.y, f: () => {
    const s = depth(n.y);
    if (!n.float) shadow(n.x, n.y, s, n.pet ? 48 : 34, n.alpha); else if (n.lift && !n.noShadow) shadow(n.x, n.y, s, 24, n.alpha * 0.6);
    if (HK.npcDraw && HK.npcDraw(n, s)) return;
    if (n.route && !n.pet && !n.float && sprite(n.id + '_w_down_stand')) {
      const t = n.route[0], dx = t.x - n.x, dy = t.y - n.y;
      if (Math.hypot(dx, dy) > 1) n.wdir = Math.abs(dx) > Math.abs(dy) * 0.8 ? (dx < 0 ? 'left' : 'right') : (dy < 0 ? 'up' : 'down');
      const fr = ['a', 'stand', 'b', 'stand'][Math.floor(n.dist / (24 * s)) % 4];
      drawSprite(n.id + '_w_' + (n.wdir || 'down') + '_' + fr, n.x, n.y, s, n.alpha);
    }
    else if (n.route && !n.pet && !n.float) drawWalker(n, n.idle, s);
    else { const hop = n.route && !n.float ? Math.abs(Math.sin(n.hop * 9)) * 7 * s : 0, bob = n.float ? Math.sin(time * 2.4 + n.x) * 6 * s : 0; drawSprite(npcFrame(n, s), n.x, n.y - hop + bob - (n.lift || 0) * s, s, n.alpha); }
    if (n.front) n.front(n, s);
  } });
  if (!P.hidden) list.push({ y: P.y, f: () => {
    const s = depth(P.y), cyc = ['a', 'stand', 'b', 'stand'];
    const fr = P.moving ? cyc[Math.floor(P.t / 0.13) % 4] : 'stand';
    const k = 1 - P.hopT / 0.55; let dy = P.hopT > 0 ? -(1 - k) * 24 - Math.sin(k * Math.PI) * 30 : 0;
    if (P.jumpT > 0) dy -= Math.sin((1 - P.jumpT / 0.35) * Math.PI) * 26 * s;
    if (act === 'board') dy -= (1 - P.alpha) * 26;
    let name = P.who + '_' + P.dir + '_' + fr;
    const o = HK.playerDraw && HK.playerDraw(s); if (o) { name = o.name || name; dy += o.dy || 0; }
    shadow(P.x, P.y, s, 32, P.alpha); drawSprite(name, P.x, P.y + dy, s, P.alpha);
  } });
  if (HK.items) HK.items(list);
  if (!C.hidden) list.push({ y: C.y, f: drawComet });
  list.sort((a, b) => a.y - b.y).forEach(o => o.f());
  if (HK.drawOver) HK.drawOver();
  for (const u of dust) { const a = 1 - u.t / 0.45; ctx.fillStyle = 'rgba(240,228,210,' + (0.7 * a) + ')'; ctx.beginPath(); ctx.ellipse(u.x, u.y, 6 + u.t * 22, 3 + u.t * 8, 0, 0, Math.PI * 2); ctx.fill(); }
  for (const g of glints) glint(g.x, g.y, 7 * (1 - g.t / 0.6) + 2, (1 - g.t / 0.6).toFixed(2), 'rgba(255,236,140,A)');
  const ct = { x: C.x, y: C.y - cometLift(depth(C.y)) };
  for (const d of fx) { if (d.t < 0) continue; const q = d.t / d.dur, e = q * q * (3 - 2 * q), tx = d.tx != null ? d.tx : ct.x, ty = d.ty != null ? d.ty : ct.y; glint(d.sx + (tx - d.sx) * e, d.sy + (ty - d.sy) * e - Math.sin(q * Math.PI) * 60, 8, (1 - q * 0.5).toFixed(2), 'rgba(255,220,90,A)'); }
  if (P.path.length) { const t = P.path[P.path.length - 1]; ctx.strokeStyle = 'rgba(255,255,255,' + (0.5 + 0.4 * Math.sin(time * 8)) + ')'; ctx.lineWidth = 4; ctx.beginPath(); ctx.ellipse(t.x, t.y, 22 * depth(t.y), 9 * depth(t.y), 0, 0, Math.PI * 2); ctx.stroke(); }
  for (const p of petals) { ctx.fillStyle = p.c; ctx.fillRect(p.x, p.y, 8 + 3 * Math.sin(time * 3 + p.ph), 7); }
  if (HK.drawFront) HK.drawFront();
}

// ---------- title card: wooden station sign, traveler choice when needed ----------
function drawCards() {
  document.querySelectorAll('.card').forEach(c => {
    const cv2 = c.querySelector('canvas'), g = cv2.getContext('2d'), who = c.dataset.who;
    const f = sprite(who + '_down_' + ['a', 'stand', 'b', 'stand'][Math.floor(time / 0.16) % 4]); if (!f) return;
    g.clearRect(0, 0, cv2.width, cv2.height);
    g.drawImage(atlasImg, f.x, f.y, f.w, f.h, 90 - f.ax * 1.05, 200 - f.ay * 1.05, f.w * 1.05, f.h * 1.05);
  });
}
function setupTitle() {
  $('tcName').textContent = SCENE.sign.zh; $('tcSub').textContent = SCENE.sign.en; $('tcPlace').textContent = SCENE.sign.place || '';
  const needWho = !P.who;
  $('tcWho').hidden = !needWho; $('tcGo').hidden = needWho;
  $('tcHint').textContent = (needWho ? '点一个小旅客出发 · Tap a traveler to start' : '') + (JUMP ? '　老师跳到：' + JUMP.zh : '');
  const go = () => {
    if (act !== 'choose') return; act = 'arrive';
    patchSave(s => { s.who = P.who; });
    $('titlecard').classList.add('gone');
    initAudio().then(() => { if (JUMP && JUMP.id !== 'arrive' && H0().jump) { parkTrain(); H0().jump(JUMP.id); } else (H0().start || startTrain)(); });
  };
  document.querySelectorAll('.card').forEach(c => c.addEventListener('click', () => { P.who = c.dataset.who; go(); }));
  $('tcGo').onclick = go;
}

// ---------- loop ----------
let last = 0;
function loop(now) {
  const dt = Math.min(0.05, (now - last) / 1000 || 0); last = now; time += dt;
  step(dt); tickPetals(dt); draw(); if (act === 'choose' && !$('tcWho').hidden) drawCards(); requestAnimationFrame(loop);
}
// start only when every picture has arrived: some scenes are drawn once from their picture when they open
function whenLoaded(im) {
  return im.complete ? Promise.resolve() : new Promise(r => { im.addEventListener('load', r, { once: true }); im.addEventListener('error', r, { once: true }); });
}
function boot() {
  const goBtn = $('tcGo'), goText = goBtn.textContent;   // on a slow connection, show that it is still loading
  goBtn.disabled = true; goBtn.textContent = '加载中… · Loading…';
  bg.src = SRC_BG; atlasImg.src = SRC_ATLAS; trainImg.src = SRC_TRAIN;
  const all = [bg, atlasImg, trainImg, ...Object.values(IMG), ...MORE_IMAGES];
  Promise.all(all.map(whenLoaded)).then(() => {
    goBtn.disabled = false; goBtn.textContent = goText;
    buildBg(); if (H0().init) H0().init(); setupTitle(); requestAnimationFrame(t => { last = t; loop(t); });
  });
}
