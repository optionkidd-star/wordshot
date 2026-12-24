/* ============================================================
   WORDSHOT · 单词靶场  (P1 · 随机靶)
   Aim Lab Gridshot 机制：随机靶位 / 打掉一个刷新一个
   背景释义屏 + 形近干扰靶池 + 错词回流 + FPS 枪械手感
   ============================================================ */
(() => {
'use strict';

/* ---------------- 工具 ---------------- */
const $ = (s) => document.querySelector(s);
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const rnd = (a, b) => a + Math.random() * (b - a);
const SANS = "'Bahnschrift','DIN Alternate','Microsoft YaHei','PingFang SC','Yu Gothic UI','Meiryo',sans-serif";
const DISPLAY = "'Bahnschrift SemiBold','Bahnschrift','DIN Alternate','Arial Narrow','Yu Gothic UI','Yu Gothic','Meiryo','Microsoft YaHei',sans-serif";
const MONO = "'Cascadia Mono','Consolas','SF Mono',monospace";
const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

/* CS 风格配色 */
const UI = {
  amber: '#f0a33a',
  amberHi: '#ffc46b',
  cream: '#f2ecdd',
  dim: '#b3a891',
  red: '#e55a52',
  green: '#7fdb6e',
  dark: '#131410'
};

function rr(c, x, y, w, h, r) {
  r = Math.min(r, w / 2, h / 2);
  c.beginPath();
  c.moveTo(x + r, y);
  c.arcTo(x + w, y, x + w, y + h, r);
  c.arcTo(x + w, y + h, x, y + h, r);
  c.arcTo(x, y + h, x, y, r);
  c.arcTo(x, y, x + w, y, r);
  c.closePath();
}
function shuffle(a) {
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    const t = a[i]; a[i] = a[j]; a[j] = t;
  }
  return a;
}
function lev(a, b) {
  if (a === b) return 0;
  const m = a.length, n = b.length;
  let prev = new Array(n + 1);
  for (let j = 0; j <= n; j++) prev[j] = j;
  for (let i = 1; i <= m; i++) {
    const cur = [i];
    for (let j = 1; j <= n; j++) {
      cur[j] = Math.min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
    }
    prev = cur;
  }
  return prev[n];
}

/* ---------------- 常量与状态 ---------------- */
const ROUND_TIME = 30;
const WORDS_PER_ROUND = 5;
const MAG = 12;
const RELOAD_TIME = 0.55;
const STORE_KEY = 'wordshot_v1';
const BGM = 60;
const GUN_OX = 0.685;
const GUN_OY = 0.89;
/* 第一人称手枪贴图（assets/gun_fp.png）：尺寸 / 旋转锚点 / 枪口 / 枪尾 / 抛壳口（贴图像素坐标） */
const GUN_IMG = { w: 846, h: 934, ax: 430, ay: 680, mx: 46, my: 62, rx: 300, ry: 190, ex: 306, ey: 150 };

const BANKS = window.WORD_BANKS;
const CATS = (window.WORD_CATS || []).filter((c) => c.banks && c.banks.some((id) => BANKS[id]));
function catBanks(c) { return c.banks.filter((id) => BANKS[id]); }
function catTotal(c) { return catBanks(c).reduce((a, id) => a + BANKS[id].words.length, 0); }
function bankCat(id) { return (BANKS[id] && BANKS[id].cat) || (CATS[0] && CATS[0].id) || 'en'; }

const canvas = $('#stage');
const ctx = canvas.getContext('2d');
const overlay = $('#overlay');
const gunImg = new Image();
gunImg.src = 'assets/gun_fp.png';

let W = 0, H = 0, DPR = 1;
let bgCanvas = null, vigCanvas = null;

let screen = 'menu';       // menu | learn | playing | result
let paused = false;
let bankId = 'primary';
let activeCat = 'en';      // 菜单当前选中的语种分类
let round = null;

/* 靶场：随机靶 */
let targets = [];          // { en, zh, isRound, x, y, w, h, appear, pop, flash, wrong, shake }
let arena = { x: 48, y: 192, w: 0, h: 0 };
let gBox = { x: 0, y: 0, w: 0, h: 0 };
const BOARD_Y = 86, BOARD_H = 78;

let particles = [], casings = [], popups = [], rings = [], tracers = [];
let hitMark = { life: 0, max: 1, good: true };
let shake = 0, dispScore = 0, promptAnim = 0, flashScreen = 0;
let mouse = { x: 0, y: 0 };
let swayX = 0, swayY = 0;
let perf = 0;
let learnDeadline = 0;
let gun = { recoil: 0, bloom: 0, ammo: MAG, reloading: false, reloadT: 0, reloadEase: 0, pendingReload: 0, muzzle: null };

/* ---------------- 存档 ---------------- */
function loadSave() {
  try {
    const raw = JSON.parse(localStorage.getItem(STORE_KEY) || 'null');
    if (raw && typeof raw === 'object') {
      raw.stats = raw.stats || {};
      return raw;
    }
  } catch (e) {}
  return { bank: 'primary', stats: {} };
}
let save = loadSave();
function persist() {
  try { localStorage.setItem(STORE_KEY, JSON.stringify(save)); } catch (e) {}
}
function wstat(bank, en) {
  const s = save.stats[bank] || (save.stats[bank] = {});
  return s[en] || (s[en] = { c: 0, w: 0, streak: 0 });
}
function peekStat(bank, en) {
  return (save.stats[bank] || {})[en] || { c: 0, w: 0, streak: 0 };
}
function masteredCount(bank) {
  const s = save.stats[bank] || {};
  let n = 0;
  for (const k in s) if (s[k].streak >= 2) n++;
  return n;
}
function bankWords(id) {
  const b = BANKS[id];
  if (!b._cache) b._cache = b.words.map(([en, zh, sub]) => ({ en, zh, sub: sub || '' }));
  return b._cache;
}

/* ---------------- 画布尺寸 / 背景 ---------------- */
function resize() {
  W = window.innerWidth;
  H = window.innerHeight;
  DPR = Math.min(2, window.devicePixelRatio || 1);
  canvas.width = Math.round(W * DPR);
  canvas.height = Math.round(H * DPR);
  canvas.style.width = W + 'px';
  canvas.style.height = H + 'px';
  buildBackdrop();
  computeArena();
}
window.addEventListener('resize', resize);

function buildBackdrop() {
  const bw = W + BGM * 2, bh = H + BGM * 2;
  bgCanvas = document.createElement('canvas');
  bgCanvas.width = Math.round(bw * DPR);
  bgCanvas.height = Math.round(bh * DPR);
  const b = bgCanvas.getContext('2d');
  b.setTransform(DPR, 0, 0, DPR, BGM * DPR, BGM * DPR);

  /* ---------- Aim Lab 风格训练房：灰色 3D 棋盘格（消失点透视） ---------- */
  const vpx = W / 2, vpy = H * 0.44;
  const xL = vpx - W * 0.335, xR = vpx + W * 0.335;
  const yT = vpy - H * 0.05;         // 后墙顶边 = 天花板交线
  const yB = vpy + H * 0.40;         // 后墙底边 = 地面交线
  const COLS = 16;
  const proj = (px, py, z) => [vpx + (px - vpx) / z, vpy + (py - vpy) / z];

  b.fillStyle = '#2a2b2f';
  b.fillRect(-BGM, -BGM, bw, bh);

  // 天花板（暗灰）
  const zCeil = (vpy - yT) / (vpy + BGM + 40);
  drawChecker(b, (u, w) => proj(xL + u * (xR - xL), yT, 1 - w * (1 - zCeil)), COLS, 7, '#5d5e63', '#515257');
  // 后墙（中灰）
  drawChecker(b, (u, v) => [xL + u * (xR - xL), yT + v * (yB - yT)], COLS, 9, '#8c8d91', '#7c7d81');
  // 左右侧墙
  const zSide = (vpx - xL) / (vpx + BGM + 40);
  drawChecker(b, (u, w) => proj(xL, yT + u * (yB - yT), 1 - w * (1 - zSide)), 9, 7, '#727378', '#64656a', 1);
  drawChecker(b, (u, w) => proj(xR, yT + u * (yB - yT), 1 - w * (1 - zSide)), 9, 7, '#6c6d72', '#5f6065', 1);
  // 地面（亮白棋盘格）
  const zFloor = (yB - vpy) / (H + BGM + 40 - vpy);
  drawChecker(b, (u, w) => proj(xL + u * (xR - xL), yB, 1 - w * (1 - zFloor)), COLS, 9, '#f1f1ef', '#d8d8d6');

  /* ---------- 光影 ---------- */
  // 天花板：靠近镜头处压暗
  let g = b.createLinearGradient(0, -BGM, 0, yT);
  g.addColorStop(0, 'rgba(8,9,12,0.66)');
  g.addColorStop(0.55, 'rgba(8,9,12,0.30)');
  g.addColorStop(1, 'rgba(8,9,12,0.12)');
  b.fillStyle = g;
  b.fillRect(-BGM, -BGM, bw, yT + BGM);

  // 后墙：上暗下亮
  g = b.createLinearGradient(0, yT, 0, yB);
  g.addColorStop(0, 'rgba(10,11,15,0.40)');
  g.addColorStop(0.45, 'rgba(10,11,15,0.06)');
  g.addColorStop(1, 'rgba(255,255,255,0.05)');
  b.fillStyle = g;
  b.fillRect(xL, yT, xR - xL, yB - yT);

  // 后墙下段：略微抬高的台座，增加纵深层次
  const ledgeY = yT + (yB - yT) * 0.64;
  g = b.createLinearGradient(0, ledgeY, 0, yB);
  g.addColorStop(0, 'rgba(255,255,255,0.11)');
  g.addColorStop(0.07, 'rgba(255,255,255,0.025)');
  g.addColorStop(1, 'rgba(0,0,0,0.12)');
  b.fillStyle = g;
  b.fillRect(xL, ledgeY, xR - xL, yB - ledgeY);
  b.fillStyle = 'rgba(255,255,255,0.22)';
  b.fillRect(xL, ledgeY, xR - xL, 2);
  b.fillStyle = 'rgba(0,0,0,0.26)';
  b.fillRect(xL, ledgeY + 2, xR - xL, 3);
  // 台座右段：方盒堆
  const cs = H * 0.088;
  drawCube(b, xR - cs * 2.62, yB - 2, cs, '#8f9094', '#a4a5a9', '#66676b');
  drawCube(b, xR - cs * 1.52, yB - 2, cs * 0.86, '#999a9e', '#aeafb3', '#6e6f73');
  drawCube(b, xR - cs * 2.50, yB - 2 - cs * 0.86, cs * 0.86, '#85868a', '#9a9b9f', '#5e5f63');

  // 地面：远处接墙处压暗、近处提亮，再向底部渐灰
  g = b.createLinearGradient(0, yB, 0, H + BGM);
  g.addColorStop(0, 'rgba(24,26,32,0.46)');
  g.addColorStop(0.10, 'rgba(24,26,32,0.12)');
  g.addColorStop(0.45, 'rgba(255,255,255,0.05)');
  g.addColorStop(1, 'rgba(112,116,126,0.34)');
  b.fillStyle = g;
  b.fillRect(-BGM, yB, bw, H + BGM - yB);

  // 中央柔光（顶灯打在房间中部）
  const spot = b.createRadialGradient(vpx, vpy + H * 0.05, 10, vpx, vpy + H * 0.05, Math.max(W, H) * 0.62);
  spot.addColorStop(0, 'rgba(255,255,255,0.11)');
  spot.addColorStop(0.5, 'rgba(255,255,255,0.035)');
  spot.addColorStop(1, 'rgba(255,255,255,0)');
  b.fillStyle = spot;
  b.fillRect(-BGM, -BGM, bw, bh);

  // 左右两侧压暗
  const sideShade = (x0, x1, a) => {
    const sg = b.createLinearGradient(x0, 0, x1, 0);
    sg.addColorStop(0, 'rgba(6,7,11,' + a + ')');
    sg.addColorStop(1, 'rgba(6,7,11,0)');
    b.fillStyle = sg;
    b.fillRect(Math.min(x0, x1) - BGM, -BGM, Math.abs(x1 - x0) + BGM, bh);
  };
  sideShade(-BGM, W * 0.30, 0.44);
  sideShade(W + BGM, W * 0.70, 0.44);

  // 空气中极淡的浮尘
  for (let i = 0; i < 46; i++) {
    const px = rndB(-BGM, W + BGM), py = rndB(-BGM, H + BGM);
    b.fillStyle = 'rgba(255,255,255,' + rndB(0.03, 0.10) + ')';
    b.beginPath(); b.arc(px, py, rndB(0.6, 1.7), 0, Math.PI * 2); b.fill();
  }

  // 顶部 / 底部压暗，保证 HUD 可读
  g = b.createLinearGradient(0, 0, 0, H * 0.18);
  g.addColorStop(0, 'rgba(9,10,17,0.50)');
  g.addColorStop(1, 'rgba(9,10,17,0)');
  b.fillStyle = g;
  b.fillRect(-BGM, -BGM, bw, H * 0.18 + BGM);

  g = b.createLinearGradient(0, H * 0.80, 0, H);
  g.addColorStop(0, 'rgba(8,10,16,0)');
  g.addColorStop(1, 'rgba(8,10,16,0.44)');
  b.fillStyle = g;
  b.fillRect(-BGM, H * 0.80, bw, H * 0.20 + BGM);

  /* ---------- 暗角 ---------- */
  vigCanvas = document.createElement('canvas');
  vigCanvas.width = Math.round(W * DPR);
  vigCanvas.height = Math.round(H * DPR);
  const v = vigCanvas.getContext('2d');
  v.setTransform(DPR, 0, 0, DPR, 0, 0);
  const vg = v.createRadialGradient(W / 2, H * 0.48, Math.min(W, H) * 0.36, W / 2, H * 0.5, Math.max(W, H) * 0.76);
  vg.addColorStop(0, 'rgba(0,0,0,0)');
  vg.addColorStop(0.66, 'rgba(10,12,20,0.16)');
  vg.addColorStop(1, 'rgba(6,8,14,0.60)');
  v.fillStyle = vg;
  v.fillRect(0, 0, W, H);
}

function rndB(a, c) { return a + Math.random() * (c - a); }

/* 在任意参数化平面上绘制棋盘格：map(u,v) -> [x,y]，u/v ∈ [0,1] */
function drawChecker(b, map, nu, nv, colA, colB, off) {
  for (let j = 0; j < nv; j++) {
    for (let i = 0; i < nu; i++) {
      const p0 = map(i / nu, j / nv);
      const p1 = map((i + 1) / nu, j / nv);
      const p2 = map((i + 1) / nu, (j + 1) / nv);
      const p3 = map(i / nu, (j + 1) / nv);
      b.fillStyle = ((i + j + (off || 0)) & 1) ? colA : colB;
      b.beginPath();
      b.moveTo(p0[0], p0[1]); b.lineTo(p1[0], p1[1]); b.lineTo(p2[0], p2[1]); b.lineTo(p3[0], p3[1]);
      b.closePath();
      b.fill();
    }
  }
}

/* 斜投影立方体：正面贴地，向右上延伸出顶面与右侧面 */
function drawCube(b, x, baseY, s, frontCol, topCol, sideCol) {
  const d = s * 0.30;
  b.save();
  // 接触阴影
  const sh = b.createRadialGradient(x + s * 0.55, baseY, s * 0.1, x + s * 0.55, baseY, s * 0.95);
  sh.addColorStop(0, 'rgba(10,10,14,0.42)');
  sh.addColorStop(1, 'rgba(10,10,14,0)');
  b.fillStyle = sh;
  b.beginPath(); b.ellipse(x + s * 0.55, baseY - 2, s * 0.92, s * 0.20, 0, 0, Math.PI * 2); b.fill();
  // 顶面
  b.fillStyle = topCol;
  b.beginPath();
  b.moveTo(x, baseY - s); b.lineTo(x + d, baseY - s - d * 0.9);
  b.lineTo(x + s + d, baseY - s - d * 0.9); b.lineTo(x + s, baseY - s);
  b.closePath(); b.fill();
  // 右侧面
  b.fillStyle = sideCol;
  b.beginPath();
  b.moveTo(x + s, baseY - s); b.lineTo(x + s + d, baseY - s - d * 0.9);
  b.lineTo(x + s + d, baseY - d * 0.9); b.lineTo(x + s, baseY);
  b.closePath(); b.fill();
  // 正面
  b.fillStyle = frontCol;
  b.fillRect(x, baseY - s, s, s);
  // 棱线
  b.strokeStyle = 'rgba(20,21,25,0.35)';
  b.lineWidth = 1.2;
  b.beginPath(); b.moveTo(x, baseY - s); b.lineTo(x + s, baseY - s); b.lineTo(x + s, baseY); b.stroke();
  b.beginPath(); b.moveTo(x + s, baseY - s); b.lineTo(x + s + d, baseY - s - d * 0.9); b.lineTo(x + s + d, baseY - d * 0.9); b.stroke();
  // 高光
  b.fillStyle = 'rgba(255,255,255,0.10)';
  b.fillRect(x, baseY - s, s, Math.max(2, s * 0.05));
  b.restore();
}

/* 计算可刷新靶子的区域，以及枪身包围盒（靶子避开） */
function computeArena() {
  const top = BOARD_Y + BOARD_H + 30;
  const bottom = H - 96;
  arena = { x: 48, y: top, w: Math.max(100, W - 96), h: Math.max(120, bottom - top) };

  // 第一人称武器贴图在静止姿态下覆盖的屏幕矩形：靶子避开它
  const p0 = { ox: W * GUN_OX, oy: H * GUN_OY, theta: 0, s: gunScale() };
  const corners = [[0, 0], [GUN_IMG.w, 0], [GUN_IMG.w, GUN_IMG.h], [0, GUN_IMG.h]];
  let minX = 1e9, minY = 1e9, maxX = -1e9, maxY = -1e9;
  for (const [ix, iy] of corners) {
    const q = gunPoint(p0, ix, iy);
    if (q.x < minX) minX = q.x;
    if (q.x > maxX) maxX = q.x;
    if (q.y < minY) minY = q.y;
    if (q.y > maxY) maxY = q.y;
  }
  gBox = { x: minX - 12, y: minY - 12, w: (maxX - minX) + 24, h: (maxY - minY) + 24 };
}

/* 长单词（德语复合词、英语短语）会自动加宽靶面，日文短词保持标准宽度 */
function targetSize(text) {
  const base = clamp(W * 0.135, 148, 206);
  const extra = clamp((text ? text.length : 8) - 9, 0, 14) * 8;
  return { w: Math.round(base + extra), h: Math.round(base * 0.37) };
}

/* ---------------- 出题器 ---------------- */
function pickRoundWords(bank, n) {
  const all = bankWords(bank);
  const lapsed = [], fresh = [], rest = [];
  for (const w of all) {
    const st = peekStat(bank, w.en);
    if (st.w > 0 && st.streak < 2) lapsed.push({ w, st });
    else if (st.c === 0 && st.w === 0) fresh.push(w);
    else rest.push(w);
  }
  shuffle(lapsed);
  lapsed.sort((a, b) => b.st.w - a.st.w);
  shuffle(fresh);
  shuffle(rest);
  const out = [];
  const usedZh = new Set();
  const take = (list) => {
    for (const w of list) {
      if (out.length >= n) return;
      if (usedZh.has(w.zh)) continue;   // 同一轮不出现释义相同的两个词
      usedZh.add(w.zh);
      out.push(w);
    }
  };
  take(lapsed.map((x) => x.w));
  take(fresh);
  take(rest);
  if (out.length < n) {
    for (const w of all) { if (out.length >= n) break; if (!out.includes(w)) out.push(w); }
  }
  return out;
}

function simScore(a, b) {
  let s = 0;
  const mn = Math.min(a.length, b.length);
  let p = 0;
  while (p < Math.min(4, mn) && a[p] === b[p]) p++;
  s += p * 1.3;
  let q = 0;
  while (q < Math.min(3, mn) && a[a.length - 1 - q] === b[b.length - 1 - q]) q++;
  s += q * 1.1;
  const dl = Math.abs(a.length - b.length);
  s += dl === 0 ? 1.5 : (dl === 1 ? 0.4 : -0.4 * dl);
  s -= lev(a, b) * 0.35;
  return s;
}

function pickDistractors(roundArr, bank, count) {
  const exclude = new Set(roundArr.map((w) => w.en));
  const zhTaken = new Set(roundArr.map((w) => w.zh));
  const scored = [];
  for (const w of bankWords(bank)) {
    if (exclude.has(w.en)) continue;
    let best = -99;
    for (const r of roundArr) best = Math.max(best, simScore(w.en, r.en));
    scored.push({ w, best });
  }
  scored.sort((a, b) => b.best - a.best);
  const pool = shuffle(scored.slice(0, Math.min(30, scored.length)).map((x) => x.w));
  const out = [];
  for (const w of pool) {
    if (out.length >= count) break;
    if (zhTaken.has(w.zh)) continue;      // 干扰项不能和本局词同义，否则会出现两个正确答案
    zhTaken.add(w.zh);
    out.push(w);
  }
  if (out.length < count) {
    for (const x of scored) {
      if (out.length >= count) break;
      if (!out.includes(x.w) && !exclude.has(x.w.en)) out.push(x.w);
    }
  }
  return out;
}

function buildRound(words) {
  round = {
    words: words.map((w) => ({ en: w.en, zh: w.zh, sub: w.sub || '' })),
    pool: [],            // 5 个本局词 + 4 个形近干扰词
    prompt: null, promptAt: 0, asked: {}, lastKill: null,
    timeLeft: ROUND_TIME, score: 0, shots: 0, hits: 0,
    combo: 0, bestCombo: 0,
    wordStats: {}
  };
  for (const w of words) round.wordStats[w.en] = { c: 0, w: 0, rts: [] };
}

/* ---------------- 屏幕切换 / DOM 界面 ---------------- */
function speak(text, say) {
  if (!('speechSynthesis' in window) || !text) return;
  try {
    window.speechSynthesis.cancel();
    const u = new SpeechSynthesisUtterance(say || text);
    const b = BANKS[bankId];
    u.lang = (b && b.lang) || 'en-US';
    u.rate = u.lang.indexOf('ja') === 0 ? 0.95 : 0.9;
    window.speechSynthesis.speak(u);
  } catch (e) {}
}

function setOverlay(cls, html) {
  overlay.className = cls;
  overlay.innerHTML = html;
}

function bankCard(id) {
  const b = BANKS[id];
  const total = b.words.length;
  const m = masteredCount(id);
  const pct = total ? Math.round((m / total) * 100) : 0;
  return '<button class="bank-card' + (id === bankId ? ' selected' : '') + '" data-bank="' + id + '">' +
    '<div class="bank-top"><span class="bank-name">' + esc(b.name) + '</span><span class="bank-check">✓</span></div>' +
    '<div class="bank-en">' + esc(b.tag || '') + '</div>' +
    '<div class="bank-meta">' + total.toLocaleString('en-US') + ' 词 · 已掌握 ' + m + '</div>' +
    '<div class="bank-bar"><i style="width:' + pct + '%"></i></div>' +
    '</button>';
}

function pickBank(id) {
  if (!BANKS[id]) return;
  bankId = id;
  activeCat = bankCat(id);
  save.bank = bankId;
  if (!save.pick || typeof save.pick !== 'object') save.pick = {};
  save.pick[activeCat] = bankId;
  persist();
}

function showMenu() {
  screen = 'menu';
  paused = false;
  if (!BANKS[bankId]) bankId = CATS.length ? catBanks(CATS[0])[0] : 'primary';
  let curCat = CATS.find((c) => c.id === activeCat);
  if (!curCat) { curCat = CATS[0]; activeCat = curCat ? curCat.id : 'en'; }

  const tabs = CATS.map((c) => {
    const on = c.id === activeCat;
    return '<button class="cat-tab' + (on ? ' selected' : '') + '" data-cat="' + c.id + '">' +
      '<span class="cat-en">' + esc(c.en || '') + '</span>' +
      '<span class="cat-name">' + esc(c.name) + '</span>' +
      '<span class="cat-meta">' + catBanks(c).length + ' 词库 · ' + catTotal(c).toLocaleString('en-US') + ' 词</span>' +
      '</button>';
  }).join('');
  const cards = (curCat ? catBanks(curCat) : []).map(bankCard).join('');

  setOverlay('', '<div class="screen menu">' +
    '<div class="menu-head">' +
      '<div class="tag">TACTICAL VOCAB TRAINER // 战术单词靶场</div>' +
      '<h1>WORDSHOT <span>单词靶场</span></h1>' +
      '<p class="sub">看背景释义屏，打出对应单词靶。30 秒一局，打掉一个刷新一个，错词自动回流。英语、日语、德语词库可自由切换。</p>' +
    '</div>' +
    '<div class="section-label">选择语种</div>' +
    '<div class="cat-tabs">' + tabs + '</div>' +
    '<div class="section-label">选择词库 <span class="section-sub">' + esc(curCat ? curCat.desc : '') + '</span></div>' +
    '<div class="bank-grid">' + cards + '</div>' +
    '<div class="mode-line"><i class="dot"></i>词义速射 · 随机靶：场上始终 4 个单词靶，打掉一个立即在别处刷出另一个；干扰项混有形近词，打错扣分并断连击</div>' +
    '<div class="menu-foot">' +
      '<button class="btn primary" id="btn-start">开始训练 <kbd>空格</kbd></button>' +
      '<div class="hint">左键开火 · R 换弹 · Esc 暂停 · 点击生词卡可听读音 · 建议佩戴耳机</div>' +
    '</div>' +
  '</div>');
}

function renderLearn(words) {
  const cards = words.map((w) =>
    '<button class="wcard" data-en="' + esc(w.en) + '" data-say="' + esc(w.sub || w.en) + '">' +
      '<div class="wc-en">' + esc(w.en) + '</div>' +
      (w.sub ? '<div class="wc-sub">' + esc(w.sub) + '</div>' : '') +
      '<div class="wc-zh">' + esc(w.zh) + '</div>' +
      '<div class="wc-hint">点击听读音</div>' +
    '</button>'
  ).join('');
  const b = BANKS[bankId];
  setOverlay('', '<div class="screen learn">' +
    '<div class="learn-head">' +
      '<div class="tag">PRE-BRIEF // 先学后测 · ' + esc(b ? b.tag : '') + '</div>' +
      '<h2>本局生词</h2>' +
      '<p class="sub">先认一遍拼写和释义，马上进入靶场。倒计时走完自动开始。</p>' +
    '</div>' +
    '<div class="word-cards">' + cards + '</div>' +
    '<div class="learn-foot">' +
      '<button class="btn primary" id="btn-fight">开始射击 <kbd>空格</kbd></button>' +
      '<div class="count-hint">准备时间 <span id="learn-cd">7.0</span> 秒</div>' +
    '</div>' +
  '</div>');
}

function renderPause() {
  setOverlay('', '<div class="screen pause">' +
    '<div class="pause-card">' +
      '<div class="tag">PAUSED // 暂停</div>' +
      '<h2>已暂停</h2>' +
      '<p class="sub">倒计时已冻结，按 Esc 或点击继续。</p>' +
      '<div class="pause-actions">' +
        '<button class="btn primary" id="btn-resume">继续训练</button>' +
        '<button class="btn ghost" id="btn-quit">结束本局</button>' +
      '</div>' +
    '</div>' +
  '</div>');
}

function showResult() {
  const acc = round.shots ? round.hits / round.shots : 0;
  const accPct = Math.round(acc * 100);
  const allRts = round.words.flatMap((w) => round.wordStats[w.en].rts);
  const avgRt = allRts.length ? allRts.reduce((a, b) => a + b, 0) / allRts.length : 0;
  const wrongTotal = round.words.reduce((a, w) => a + round.wordStats[w.en].w, 0);
  let grade = 'C';
  if (acc >= 0.9 && round.hits >= 16) grade = 'S';
  else if (acc >= 0.8 && round.hits >= 11) grade = 'A';
  else if (acc >= 0.65 && round.hits >= 6) grade = 'B';

  const rows = round.words.map((w) => {
    const rs = round.wordStats[w.en];
    const ok = rs.w === 0 && rs.c > 0;
    const tag = ok ? ('命中 ' + rs.c + ' 次') : (rs.c === 0 && rs.w === 0 ? '未测试' : '答错 ' + rs.w + ' 次');
    return '<div class="rw ' + (ok ? 'ok' : 'bad') + '">' +
      '<span class="rw-mark">' + (ok ? '✓' : '✗') + '</span>' +
      '<b>' + esc(w.en) + '</b>' +
      (w.sub ? '<i class="rw-sub">' + esc(w.sub) + '</i>' : '') +
      '<span class="rw-zh">' + esc(w.zh) + '</span>' +
      '<span class="rw-tag">' + tag + '</span>' +
      '</div>';
  }).join('');

  setOverlay('', '<div class="screen result">' +
    '<div class="res-head"><div class="tag">ROUND COMPLETE // 训练结算</div><h2>训练结算</h2></div>' +
    '<div class="res-top">' +
      '<div class="grade grade-' + grade + '">' + grade + '</div>' +
      '<div class="res-stats">' +
        '<div class="stat"><label>得分</label><b>' + round.score.toLocaleString('en-US') + '</b></div>' +
        '<div class="stat"><label>准确率</label><b>' + accPct + '%</b></div>' +
        '<div class="stat"><label>命中 / 开火</label><b>' + round.hits + ' / ' + round.shots + '</b></div>' +
        '<div class="stat"><label>平均反应</label><b>' + (avgRt ? avgRt.toFixed(2) + 's' : '—') + '</b></div>' +
        '<div class="stat"><label>最高连击</label><b>×' + round.bestCombo + '</b></div>' +
        '<div class="stat"><label>答错次数</label><b>' + wrongTotal + '</b></div>' +
      '</div>' +
    '</div>' +
    '<div class="rw-title">本局词表 <span>' + (wrongTotal > 0 ? '错词已进入复习队列，下一局优先出现' : '全部答对，继续保持') + '</span></div>' +
    '<div class="rw-list">' + rows + '</div>' +
    '<div class="res-actions">' +
      '<button class="btn primary" id="btn-again">再来一局 <kbd>空格</kbd></button>' +
      '<button class="btn" id="btn-retry">加练本局词</button>' +
      '<button class="btn ghost" id="btn-menu">返回菜单</button>' +
    '</div>' +
  '</div>');
}

/* ---------------- 流程 ---------------- */
function clearFx() {
  particles = []; casings = []; popups = []; rings = []; tracers = [];
  hitMark = { life: 0, max: 1, good: true };
  shake = 0; flashScreen = 0; promptAnim = 0;
}

function startLearn() {
  Sound.init();
  Sound.ui();
  const words = pickRoundWords(bankId, WORDS_PER_ROUND);
  buildRound(words);
  screen = 'learn';
  paused = false;
  clearFx();
  targets = [];
  renderLearn(words);
  learnDeadline = performance.now() + 7000;
}

function startRetry() {
  Sound.init();
  Sound.ui();
  const words = round.words.map((w) => ({ en: w.en, zh: w.zh, sub: w.sub || '' }));
  buildRound(words);
  screen = 'learn';
  beginPlay();
}

function beginPlay() {
  if (screen !== 'learn') return;
  Sound.init();
  screen = 'playing';
  paused = false;
  setOverlay('empty', '');

  const distract = pickDistractors(round.words, bankId, 4);
  round.pool = round.words.map((w) => ({ en: w.en, zh: w.zh, isRound: true }))
    .concat(distract.map((w) => ({ en: w.en, zh: w.zh, isRound: false })));

  targets = [];
  computeArena();
  round.timeLeft = ROUND_TIME;
  round.score = 0; round.shots = 0; round.hits = 0; round.combo = 0; round.bestCombo = 0;
  round.asked = {};
  round.lastKill = null;
  for (const k in round.wordStats) round.wordStats[k] = { c: 0, w: 0, rts: [] };

  dispScore = 0;
  gun = { recoil: 0, bloom: 0, ammo: MAG, reloading: false, reloadT: 0, reloadEase: 0, pendingReload: 0, muzzle: null };
  clearFx();

  // 初始 4 个靶：3 个本局词 + 1 个形近干扰
  const rPool = shuffle(round.pool.filter((w) => w.isRound));
  const dPool = shuffle(round.pool.filter((w) => !w.isRound));
  const initial = rPool.slice(0, 3).concat(dPool.slice(0, 1));
  for (const w of initial) spawnTarget(w);

  choosePrompt(null);
  Sound.start();
}

function setPause(v) {
  if (screen !== 'playing') return;
  paused = v;
  if (v) renderPause();
  else setOverlay('empty', '');
}

function endRound() {
  if (screen !== 'playing') return;
  screen = 'result';
  paused = false;
  gun.muzzle = null;
  tracers = [];
  targets = [];
  save.bank = bankId;
  for (const w of round.words) {
    const st = wstat(bankId, w.en);
    const rs = round.wordStats[w.en];
    st.c += rs.c;
    st.w += rs.w;
    if (rs.w === 0 && rs.c > 0) st.streak += 1;
    else if (rs.w > 0) st.streak = 0;
  }
  persist();
  Sound.end();
  showResult();
}

/* ---------------- 出题轮转 / 随机刷新 ---------------- */
function choosePrompt(excludeEn) {
  const aliveRound = targets.filter((t) => t.isRound);
  let src = aliveRound.filter((t) => t.en !== excludeEn);
  if (!src.length) src = aliveRound;
  if (!src.length) return;
  let min = Infinity;
  for (const t of src) min = Math.min(min, round.asked[t.en] || 0);
  const cands = src.filter((t) => (round.asked[t.en] || 0) === min);
  const pick = cands[Math.floor(Math.random() * cands.length)];
  round.asked[pick.en] = (round.asked[pick.en] || 0) + 1;
  round.prompt = { en: pick.en, zh: pick.zh };
  round.promptAt = performance.now();
  promptAnim = 1;
}

function pickSpawnWord(excludeSet, mustRound) {
  const alive = new Set(targets.map((t) => t.en));
  let cands = round.pool.filter((w) => !alive.has(w.en) && !excludeSet.has(w.en) && (!mustRound || w.isRound));
  if (!cands.length && mustRound) cands = round.pool.filter((w) => !alive.has(w.en) && w.isRound);
  if (!cands.length) cands = round.pool.filter((w) => !alive.has(w.en));
  if (!cands.length) return null;
  return cands[Math.floor(Math.random() * cands.length)];
}

function rectsHit(a, b, pad) {
  return !(a.x + a.w + pad <= b.x || b.x + b.w + pad <= a.x || a.y + a.h + pad <= b.y || b.y + b.h + pad <= a.y);
}
function circleHitsRect(cx, cy, r, rect) {
  const nx = clamp(cx, rect.x, rect.x + rect.w);
  const ny = clamp(cy, rect.y, rect.y + rect.h);
  const dx = cx - nx, dy = cy - ny;
  return dx * dx + dy * dy < r * r;
}

function findSpawnPos(sz) {
  const last = round ? round.lastKill : null;
  const maxX = Math.max(arena.x + 1, arena.x + arena.w - sz.w);
  const maxY = Math.max(arena.y + 1, arena.y + arena.h - sz.h);
  for (let attempt = 0; attempt < 170; attempt++) {
    const shrink = attempt > 110 ? 0.6 : 0;
    const x = rnd(arena.x, maxX);
    const y = rnd(arena.y, maxY);
    const r = { x, y, w: sz.w, h: sz.h };
    if (rectsHit(r, gBox, 10)) continue;
    if (last && circleHitsRect(last.x, last.y, 128 * (1 - shrink), r)) continue;
    let bad = false;
    for (const t of targets) {
      if (rectsHit(r, t, 16 - shrink * 12)) { bad = true; break; }
    }
    if (bad) continue;
    return { x, y };
  }
  // 兜底：栅格找一个空位
  for (let y = arena.y; y <= maxY; y += 36) {
    for (let x = arena.x; x <= maxX; x += 36) {
      const r = { x, y, w: sz.w, h: sz.h };
      if (rectsHit(r, gBox, 6)) continue;
      let bad = false;
      for (const t of targets) {
        if (rectsHit(r, t, 8)) { bad = true; break; }
      }
      if (!bad) return { x, y };
    }
  }
  return { x: rnd(arena.x, maxX), y: rnd(arena.y, maxY) };
}

function spawnTarget(word) {
  const sz = targetSize(word.en);
  const pos = findSpawnPos(sz);
  const t = {
    en: word.en, zh: word.zh, isRound: !!word.isRound,
    x: pos.x, y: pos.y, w: sz.w, h: sz.h,
    seed: Math.random(),
    appear: 0, pop: 0, flash: 0.55, wrong: 0, shake: 0
  };
  targets.push(t);
  const cx = pos.x + sz.w / 2, cy = pos.y + sz.h / 2;
  rings.push({ x: cx, y: cy, r: sz.w * 0.32, vr: 150, life: 0.30, max: 0.30, lw: 2.2, rgb: '110,232,250' });
  return t;
}

/* 删掉被打碎的靶，并在别处补一个新的（“打掉一个出现另一个”） */
function respawnAfterKill(deadEn) {
  const needRound = !targets.some((t) => t.isRound);
  const w = pickSpawnWord(new Set([deadEn]), needRound);
  if (w) spawnTarget(w);
}

function targetAt(x, y) {
  for (const t of targets) {
    if (x >= t.x && x <= t.x + t.w && y >= t.y && y <= t.y + t.h) return t;
  }
  return null;
}

/* ---------------- 开火 ---------------- */
function tryFire() {
  if (screen !== 'playing' || paused) return;
  if (gun.reloading) { Sound.dry(); return; }
  if (gun.ammo <= 0) { startReload(); return; }
  const now = performance.now();
  gun.ammo--;
  round.shots++;
  gun.recoil = Math.min(1.4, gun.recoil + 1);
  gun.bloom = Math.min(26, gun.bloom + 11);
  shake = Math.min(14, shake + 5);
  gun.muzzle = { life: 0.06, max: 0.06, rot: Math.random() * Math.PI * 2, scale: rnd(0.82, 1.35) };
  Sound.shot();

  const mz = muzzleWorld();
  tracers.push({ x1: mz.x, y1: mz.y, x2: mouse.x, y2: mouse.y, life: 0.05, max: 0.05 });
  spawnCasing();

  const t = targetAt(mouse.x, mouse.y);
  if (t) {
    if (t.en === round.prompt.en) onCorrectHit(t, now);
    else onWrongHit(t, now);
  } else {
    puff(mouse.x, mouse.y);
  }
  if (gun.ammo <= 0) gun.pendingReload = 0.16;
}

function onCorrectHit(t, now) {
  const w = round.prompt;
  const rt = Math.max(0.12, (now - round.promptAt) / 1000);
  round.hits++;
  round.combo++;
  round.bestCombo = Math.max(round.bestCombo, round.combo);
  const ws = round.wordStats[w.en];
  ws.c++;
  ws.rts.push(rt);

  const speed = Math.round(clamp(1 - rt / 2.4, 0, 1) * 100);
  const mult = 1 + Math.min(round.combo, 10) * 0.1;
  const gain = Math.round((100 + speed) * mult);
  round.score += gain;

  const cx = t.x + t.w / 2, cy = t.y + t.h / 2;
  popups.push({ x: cx, y: cy - 10, text: '+' + gain, color: '#c8fbff', life: 0.8, max: 0.8, size: 27 });
  hitMark = { life: 0.16, max: 0.16, good: true };
  shatter(cx, cy, t, false);
  rings.push({ x: cx, y: cy, r: 16, vr: 300, life: 0.34, max: 0.34, lw: 3, rgb: '124,236,251' });
  Sound.hit(round.combo);

  round.lastKill = { x: mouse.x, y: mouse.y };
  const deadEn = t.en;
  const i = targets.indexOf(t);
  if (i >= 0) targets.splice(i, 1);
  respawnAfterKill(deadEn);
  choosePrompt(null);
}

function onWrongHit(t) {
  // 错误记在被提问的词上（没认出 prompt 的释义）
  const ws = round.wordStats[round.prompt.en];
  if (ws) ws.w++;
  round.combo = 0;
  round.score = Math.max(0, round.score - 50);

  const cx = t.x + t.w / 2, cy = t.y + t.h / 2;
  popups.push({ x: cx, y: cy - 10, text: '-50', color: '#ff6b5e', life: 0.7, max: 0.7, size: 24 });
  hitMark = { life: 0.24, max: 0.24, good: false };
  flashScreen = 1;
  shake += 3;
  Sound.wrong();
  shatter(cx, cy, t, true);
  rings.push({ x: cx, y: cy, r: 14, vr: 260, life: 0.3, max: 0.3, lw: 2.5, rgb: '229,90,82' });

  round.lastKill = { x: mouse.x, y: mouse.y };
  const deadEn = t.en;
  const i = targets.indexOf(t);
  if (i >= 0) targets.splice(i, 1);
  respawnAfterKill(deadEn);
}

function startReload() {
  if (gun.reloading || gun.ammo === MAG) return;
  gun.reloading = true;
  gun.reloadT = 0;
  gun.pendingReload = 0;
  Sound.reloadOut();
}

function spawnCasing() {
  const p = poseNow();
  const w = gunPoint(p, GUN_IMG.ex, GUN_IMG.ey);
  casings.push({ x: w.x, y: w.y, vx: rnd(130, 310), vy: rnd(-260, -90), rot: rnd(0, 6.28), vr: rnd(-15, 15), life: 1.0, max: 1.0 });
}

function shatter(x, y, rect, red) {
  const cols = red
    ? ['#ff6b5e', '#ffb199', '#ffd8c8', '#c0442f', '#ff8a70']
    : ['#a8f7ff', '#5be3f5', '#27bfe0', '#e0feff', '#6ee9fa'];
  for (let k = 0; k < 24; k++) {
    const px = rect ? x + rnd(-rect.w * 0.38, rect.w * 0.38) : x;
    const py = rect ? y + rnd(-rect.h * 0.34, rect.h * 0.34) : y;
    const ang = Math.atan2(py - y, px - x) + rnd(-0.55, 0.55);
    const sp = rnd(90, 480);
    const life = rnd(0.3, 0.66);
    const roll = Math.random();
    const shape = red ? (roll < 0.5 ? 'line' : 'rect') : (roll < 0.42 ? 'wing' : (roll < 0.72 ? 'line' : 'rect'));
    particles.push({
      x: px, y: py,
      vx: Math.cos(ang) * sp, vy: Math.sin(ang) * sp - 60,
      grav: shape === 'wing' ? 420 : 720, size: rnd(2.4, 6.4), rot: rnd(0, 6.28), vr: rnd(-11, 11),
      life, max: life, color: cols[(Math.random() * cols.length) | 0],
      shape
    });
  }
  // 命中处的光雾
  for (let k = 0; k < 5; k++) {
    const life = rnd(0.3, 0.55);
    particles.push({
      x: x + rnd(-14, 14), y: y + rnd(-10, 10),
      vx: rnd(-60, 60), vy: rnd(-70, -15), grav: 60,
      size: rnd(12, 26), rot: 0, vr: 0,
      life, max: life, color: red ? '#b8503c' : '#7fe6f4', shape: 'dust'
    });
  }
}

function puff(x, y) {
  for (let k = 0; k < 6; k++) {
    const life = rnd(0.18, 0.4);
    particles.push({
      x: x + rnd(-5, 5), y: y + rnd(-5, 5),
      vx: rnd(-50, 50), vy: rnd(-70, -10), grav: 90,
      size: rnd(2, 4.6), rot: rnd(0, 6.28), vr: rnd(-5, 5),
      life, max: life, color: '#d6e2ea', shape: 'rect'
    });
  }
}

/* ---------------- 武器姿态 ---------------- */
function gunScale() {
  return clamp(Math.min(W * 0.37 / GUN_IMG.w, H * 0.56 / GUN_IMG.h), 0.3, 1.6);
}
function poseNow() {
  const s = gunScale();
  const theta = gun.recoil * 0.05 + gun.reloadEase * 0.24 + Math.sin(perf * 1.2) * 0.003;
  const back = gun.recoil * 15;
  const ox = W * GUN_OX + swayX + back * 0.45 + gun.reloadEase * 12;
  const oy = H * GUN_OY + swayY + Math.sin(perf * 1.7) * 1.4 + back * 0.8 + gun.reloadEase * 34;
  return { ox, oy, theta, s };
}
function localToWorld(p, lx, ly) {
  const c = Math.cos(p.theta), sn = Math.sin(p.theta);
  return { x: p.ox + p.s * (lx * c - ly * sn), y: p.oy + p.s * (lx * sn + ly * c) };
}
/* 贴图内像素坐标（左上角为原点）→ 世界坐标 */
function gunPoint(p, ix, iy) {
  return localToWorld(p, ix - GUN_IMG.ax, iy - GUN_IMG.ay);
}
function muzzleWorld() { return gunPoint(poseNow(), GUN_IMG.mx, GUN_IMG.my); }

function update(dt) {
  const lookX = clamp(-(mouse.x - W / 2) * 0.016, -18, 18);
  const lookY = clamp(-(mouse.y - H / 2) * 0.012, -11, 11);
  swayX += (lookX - swayX) * Math.min(1, dt * 8);
  swayY += (lookY - swayY) * Math.min(1, dt * 8);

  gun.recoil *= Math.exp(-dt * 13);
  gun.bloom += (0 - gun.bloom) * Math.min(1, dt * 9);
  if (gun.pendingReload > 0) {
    gun.pendingReload -= dt;
    if (gun.pendingReload <= 0 && gun.ammo <= 0 && !gun.reloading) startReload();
  }
  if (gun.reloading) {
    gun.reloadT += dt;
    if (gun.reloadT >= RELOAD_TIME) {
      gun.reloading = false;
      gun.reloadT = 0;
      gun.ammo = MAG;
      Sound.reloadIn();
    }
  }
  const rEaseTarget = gun.reloading ? Math.sin(clamp(gun.reloadT / RELOAD_TIME, 0, 1) * Math.PI) : 0;
  gun.reloadEase += (rEaseTarget - gun.reloadEase) * Math.min(1, dt * 16);
  if (gun.muzzle) {
    gun.muzzle.life -= dt;
    if (gun.muzzle.life <= 0) gun.muzzle = null;
  }
  shake *= Math.exp(-dt * 10);
  flashScreen *= Math.exp(-dt * 8);
  promptAnim *= Math.exp(-dt * 7);
  if (hitMark.life > 0) hitMark.life -= dt;

  for (const t of targets) {
    t.appear = Math.min(1, t.appear + dt / 0.16);
    t.pop *= Math.exp(-dt * 8);
    t.flash *= Math.exp(-dt * 9);
    t.wrong *= Math.exp(-dt * 6);
    t.shake *= Math.exp(-dt * 7);
  }
  for (let i = particles.length - 1; i >= 0; i--) {
    const p = particles[i];
    p.life -= dt;
    if (p.life <= 0) { particles.splice(i, 1); continue; }
    p.vy += p.grav * dt;
    p.x += p.vx * dt; p.y += p.vy * dt; p.rot += p.vr * dt;
  }
  for (let i = casings.length - 1; i >= 0; i--) {
    const c = casings[i];
    c.life -= dt;
    if (c.life <= 0) { casings.splice(i, 1); continue; }
    c.vy += 920 * dt;
    c.x += c.vx * dt; c.y += c.vy * dt; c.rot += c.vr * dt;
  }
  for (let i = popups.length - 1; i >= 0; i--) {
    const p = popups[i];
    p.life -= dt;
    if (p.life <= 0) { popups.splice(i, 1); continue; }
    p.y -= 48 * dt;
  }
  for (let i = rings.length - 1; i >= 0; i--) {
    const r = rings[i];
    r.life -= dt;
    if (r.life <= 0) { rings.splice(i, 1); continue; }
    r.r += r.vr * dt;
  }
  for (let i = tracers.length - 1; i >= 0; i--) {
    tracers[i].life -= dt;
    if (tracers[i].life <= 0) tracers.splice(i, 1);
  }

  if (screen === 'learn') {
    const remain = Math.max(0, (learnDeadline - performance.now()) / 1000);
    const el = document.getElementById('learn-cd');
    if (el) el.textContent = remain.toFixed(1);
    if (remain <= 0) beginPlay();
  }
  if (screen === 'playing') {
    if (!paused) {
      round.timeLeft -= dt;
      dispScore += (round.score - dispScore) * Math.min(1, dt * 12);
      if (round.timeLeft <= 0) {
        round.timeLeft = 0;
        dispScore = round.score;
        endRound();
      }
    }
  }
}

/* ---------------- 渲染 ---------------- */
function render(now) {
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);

  ctx.drawImage(bgCanvas, -BGM - swayX * 0.7, -BGM - swayY * 0.7, W + BGM * 2, H + BGM * 2);

  if (screen === 'playing') drawMeaningBoard();

  const shx = rnd(-1, 1) * shake;
  const shy = rnd(-1, 1) * shake;
  ctx.save();
  ctx.translate(shx, shy);
  if (screen === 'playing') {
    drawTargets(now);
    drawTracers();
    drawParticles();
    drawRings();
    drawCasings();
    drawPopups();
  }
  ctx.restore();

  drawGun();

  ctx.drawImage(vigCanvas, 0, 0, W, H);

  if (screen === 'playing') {
    if (flashScreen > 0.02) {
      ctx.fillStyle = 'rgba(255,60,80,' + (0.085 * flashScreen) + ')';
      ctx.fillRect(0, 0, W, H);
    }
    drawHUD(now);
    drawCrosshair();
    drawHitmark();
  }
}

/* 背景：当前目标释义屏（Aim Lab 风格切角紫色牌 + 青色角标） */
function drawMeaningBoard() {
  if (!round || !round.prompt) return;
  const text = round.prompt.zh;
  let fs = 34;
  ctx.save();

  ctx.font = '600 ' + fs + 'px ' + SANS;
  let tw = ctx.measureText(text).width;
  const maxTw = Math.min(W - 420, 560);
  if (tw > maxTw) {
    fs = Math.max(17, fs * maxTw / tw);
    ctx.font = '600 ' + fs + 'px ' + SANS;
    tw = ctx.measureText(text).width;
  }
  const bw = clamp(tw + 190, 380, Math.min(W - 120, 760));
  const bh = BOARD_H;
  const bx = W / 2 - bw / 2, by = BOARD_Y;
  const cut = 14;
  const sc = 1 + promptAnim * 0.018;

  ctx.translate(W / 2, by + bh / 2);
  ctx.scale(sc, sc);
  ctx.translate(-W / 2, -(by + bh / 2));

  // 牌体路径（切角）
  const plate = () => {
    ctx.beginPath();
    ctx.moveTo(bx + cut, by);
    ctx.lineTo(bx + bw - cut, by);
    ctx.lineTo(bx + bw, by + cut);
    ctx.lineTo(bx + bw, by + bh - cut);
    ctx.lineTo(bx + bw - cut, by + bh);
    ctx.lineTo(bx + cut, by + bh);
    ctx.lineTo(bx, by + bh - cut);
    ctx.lineTo(bx, by + cut);
    ctx.closePath();
  };

  // 投影
  ctx.save();
  ctx.shadowColor = 'rgba(6,8,18,0.55)';
  ctx.shadowBlur = 22;
  ctx.shadowOffsetY = 8;
  plate();
  ctx.fillStyle = 'rgba(22,22,56,0.88)';
  ctx.fill();
  ctx.restore();

  // 牌面
  const g = ctx.createLinearGradient(0, by, 0, by + bh);
  g.addColorStop(0, 'rgba(64,62,124,0.94)');
  g.addColorStop(0.5, 'rgba(44,43,96,0.94)');
  g.addColorStop(1, 'rgba(29,29,70,0.95)');
  plate();
  ctx.fillStyle = g;
  ctx.fill();

  ctx.save();
  plate();
  ctx.clip();
  // 斜向高光
  const hl = ctx.createLinearGradient(bx, by, bx + bw * 0.6, by + bh);
  hl.addColorStop(0, 'rgba(190,200,255,0.16)');
  hl.addColorStop(0.5, 'rgba(190,200,255,0)');
  ctx.fillStyle = hl;
  ctx.fillRect(bx, by, bw, bh);
  // 细扫描线
  ctx.fillStyle = 'rgba(255,255,255,0.028)';
  for (let y = by; y < by + bh; y += 4) ctx.fillRect(bx, y, bw, 1);
  // 提示切换时青色扫光
  if (promptAnim > 0.03) {
    const k = clamp(1 - promptAnim, 0, 1);
    const sweep = ctx.createLinearGradient(bx, 0, bx + bw, 0);
    sweep.addColorStop(0, 'rgba(103,232,248,0)');
    sweep.addColorStop(clamp(k, 0.02, 0.98), 'rgba(125,238,252,' + (0.34 * promptAnim) + ')');
    sweep.addColorStop(1, 'rgba(103,232,248,0)');
    ctx.fillStyle = sweep;
    ctx.fillRect(bx, by, bw, bh);
  }
  ctx.restore();

  // 边框
  plate();
  ctx.strokeStyle = 'rgba(168,196,255,0.36)';
  ctx.lineWidth = 1.5;
  ctx.stroke();

  // 四角青色角标
  ctx.strokeStyle = '#74e9f9';
  ctx.lineWidth = 2.4;
  ctx.lineCap = 'butt';
  const cl = 18;
  const corners = [
    [bx + 2, by + 2 + cl, bx + 2, by + 2, bx + 2 + cl, by + 2],
    [bx + bw - 2 - cl, by + 2, bx + bw - 2, by + 2, bx + bw - 2, by + 2 + cl],
    [bx + bw - 2, by + bh - 2 - cl, bx + bw - 2, by + bh - 2, bx + bw - 2 - cl, by + bh - 2],
    [bx + 2 + cl, by + bh - 2, bx + 2, by + bh - 2, bx + 2, by + bh - 2 - cl]
  ];
  for (const c of corners) {
    ctx.beginPath(); ctx.moveTo(c[0], c[1]); ctx.lineTo(c[2], c[3]); ctx.lineTo(c[4], c[5]); ctx.stroke();
  }

  // 小标签
  ctx.textBaseline = 'middle';
  ctx.textAlign = 'left';
  ctx.fillStyle = '#8fe6f6';
  ctx.font = '600 11px ' + DISPLAY;
  ctx.fillText('目标释义  //  M E A N I N G', bx + 26, by + 19);
  ctx.textAlign = 'right';
  ctx.fillStyle = 'rgba(214,226,255,0.72)';
  ctx.fillText('T A R G E T', bx + bw - 26, by + 19);

  // 释义正文
  ctx.textAlign = 'center';
  ctx.save();
  ctx.shadowColor = 'rgba(8,10,26,0.85)';
  ctx.shadowBlur = 8;
  ctx.shadowOffsetY = 2;
  ctx.fillStyle = '#f7faff';
  ctx.font = '600 ' + fs + 'px ' + SANS;
  ctx.fillText(text, W / 2, by + bh * 0.62);
  ctx.restore();

  // 切换时的下划线
  if (promptAnim > 0.03) {
    ctx.fillStyle = 'rgba(116,233,249,' + (0.9 * promptAnim) + ')';
    ctx.fillRect(W / 2 - tw / 2, by + bh * 0.62 + fs * 0.62, tw * clamp(promptAnim, 0, 1), 2);
  }
  ctx.restore();
}

/* 随机靶渲染：Aim Lab 风格青色发光球靶（胶囊球体 + 白色单词） */
function drawTargets(now) {
  const hoverT = screen === 'playing' ? targetAt(mouse.x, mouse.y) : null;
  for (const t of targets) {
    const cx = t.x + t.w / 2, cy = t.y + t.h / 2;
    const hover = t === hoverT && !paused && !gun.reloading;
    const ap = clamp(t.appear, 0, 1);
    const ease = 1 - Math.pow(1 - ap, 3);
    const scale = (0.72 + 0.28 * ease) * (1 + t.pop * 0.08 + (hover ? 0.022 : 0));
    const shx = Math.sin(now * 0.06) * 8 * t.shake;
    const r = t.h * 0.5;
    const wrongK = clamp(t.wrong, 0, 1);
    const bob = Math.sin(now * 0.0021 + t.seed * 23) * 1.8;

    ctx.save();
    ctx.globalAlpha = clamp(ap * 1.6, 0, 1);
    ctx.translate(cx + shx, cy + bob);
    ctx.scale(scale, scale);
    const x = -t.w / 2, y = -t.h / 2;

    // 悬浮软投影（落在靶体下方）
    ctx.save();
    ctx.translate(6, r + 26);
    ctx.scale(1, 0.32);
    const sh = ctx.createRadialGradient(0, 0, 2, 0, 0, t.w * 0.46);
    sh.addColorStop(0, 'rgba(10,16,24,0.40)');
    sh.addColorStop(0.6, 'rgba(10,16,24,0.16)');
    sh.addColorStop(1, 'rgba(10,16,24,0)');
    ctx.fillStyle = sh;
    ctx.beginPath(); ctx.arc(0, 0, t.w * 0.46, 0, Math.PI * 2); ctx.fill();
    ctx.restore();

    // 外发光主体
    ctx.save();
    ctx.shadowColor = wrongK > 0.2 ? 'rgba(255,84,72,0.90)' : (hover ? 'rgba(160,246,255,0.95)' : 'rgba(58,218,244,0.82)');
    ctx.shadowBlur = hover ? 32 : 24;
    const g = ctx.createLinearGradient(0, -r, 0, r);
    if (wrongK > 0.25) {
      g.addColorStop(0, '#ffd4cc'); g.addColorStop(0.45, '#ff8274'); g.addColorStop(1, '#c63b33');
    } else {
      g.addColorStop(0, hover ? '#ecfeff' : '#cafbff');
      g.addColorStop(0.40, hover ? '#86edf9' : '#56dcf0');
      g.addColorStop(0.78, hover ? '#33bde0' : '#22a8cc');
      g.addColorStop(1, hover ? '#1789ad' : '#137b9d');
    }
    rr(ctx, x, y, t.w, t.h, r);
    ctx.fillStyle = g;
    ctx.fill();
    ctx.restore();

    // 球面高光 + 底部反光 + 细纹理
    ctx.save();
    rr(ctx, x, y, t.w, t.h, r);
    ctx.clip();
    const hl = ctx.createRadialGradient(-t.w * 0.14, -r * 0.62, 2, -t.w * 0.14, -r * 0.62, t.w * 0.46);
    hl.addColorStop(0, 'rgba(255,255,255,0.88)');
    hl.addColorStop(0.3, 'rgba(255,255,255,0.25)');
    hl.addColorStop(1, 'rgba(255,255,255,0)');
    ctx.fillStyle = hl;
    ctx.fillRect(x, y, t.w, t.h);
    // 顶部细亮边
    ctx.fillStyle = 'rgba(255,255,255,0.30)';
    rr(ctx, x + r * 0.6, y + 2.5, t.w - r * 1.2, Math.max(2, t.h * 0.07), r);
    ctx.fill();
    // 底部暗部（球体体积感）
    const bl = ctx.createLinearGradient(0, r * 0.1, 0, r);
    bl.addColorStop(0, 'rgba(4,62,96,0)');
    bl.addColorStop(1, 'rgba(4,50,82,0.50)');
    ctx.fillStyle = bl;
    ctx.fillRect(x, y, t.w, t.h);
    // 横向细纹（扫描线质感）
    ctx.fillStyle = 'rgba(255,255,255,0.045)';
    for (let yy = y + 3; yy < y + t.h; yy += 5) ctx.fillRect(x, yy, t.w, 1);
    ctx.restore();

    // 状态染色
    if (t.flash > 0.02) {
      rr(ctx, x, y, t.w, t.h, r);
      ctx.fillStyle = 'rgba(236,254,255,' + (0.62 * t.flash) + ')';
      ctx.fill();
    }
    if (wrongK > 0.02) {
      rr(ctx, x, y, t.w, t.h, r);
      ctx.fillStyle = 'rgba(255,84,72,' + (0.42 * wrongK) + ')';
      ctx.fill();
    }

    // 轮缘
    rr(ctx, x + 0.75, y + 0.75, t.w - 1.5, t.h - 1.5, r - 0.75);
    ctx.lineWidth = hover ? 2.2 : 1.4;
    ctx.strokeStyle = hover ? 'rgba(255,255,255,0.95)' : 'rgba(214,250,255,0.55)';
    ctx.stroke();

    if (hover) {
      ctx.save();
      ctx.shadowColor = 'rgba(120,238,255,0.9)';
      ctx.shadowBlur = 12;
      brackets(ctx, x - 5, y - 5, t.w + 10, t.h + 10, 12, 2.4, 'rgba(222,252,255,0.96)');
      ctx.restore();
    }

    // 靶面单词（白字 + 深青描边）
    const txt = t.en.toUpperCase();
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    let fs = clamp(t.w * 0.112, 15, 23);
    ctx.font = '700 ' + fs + 'px ' + DISPLAY;
    const maxTw = t.w - 34;
    const tw = ctx.measureText(txt).width;
    if (tw > maxTw) {
      fs = Math.max(11, fs * maxTw / tw);
      ctx.font = '700 ' + fs + 'px ' + DISPLAY;
    }
    ctx.lineJoin = 'round';
    ctx.lineWidth = Math.max(3, fs * 0.20);
    ctx.strokeStyle = 'rgba(5,56,84,0.72)';
    ctx.strokeText(txt, 0, 1);
    ctx.fillStyle = 'rgba(3,44,68,0.42)';
    ctx.fillText(txt, 0.8, 1.9);
    ctx.fillStyle = '#ffffff';
    ctx.fillText(txt, 0, 0.5);
    ctx.restore();
  }
  ctx.globalAlpha = 1;
}

function brackets(c, x, y, w, h, len, lw, color) {
  c.save();
  c.strokeStyle = color;
  c.lineWidth = lw;
  c.lineCap = 'butt';
  const t = 2.5;
  const pts = [
    [x + t, y + t + len, x + t, y + t, x + t + len, y + t],
    [x + w - t - len, y + t, x + w - t, y + t, x + w - t, y + t + len],
    [x + w - t, y + h - t - len, x + w - t, y + h - t, x + w - t - len, y + h - t],
    [x + t + len, y + h - t, x + t, y + h - t, x + t, y + h - t - len]
  ];
  for (const p of pts) {
    c.beginPath();
    c.moveTo(p[0], p[1]); c.lineTo(p[2], p[3]); c.lineTo(p[4], p[5]);
    c.stroke();
  }
  c.restore();
}

function drawTracers() {
  for (const t of tracers) {
    const k = t.life / t.max;
    ctx.save();
    ctx.strokeStyle = 'rgba(110,230,255,' + (0.24 * k) + ')';
    ctx.lineWidth = 5;
    ctx.beginPath(); ctx.moveTo(t.x1, t.y1); ctx.lineTo(t.x2, t.y2); ctx.stroke();
    ctx.strokeStyle = 'rgba(236,253,255,' + (0.92 * k) + ')';
    ctx.lineWidth = 1.6;
    ctx.beginPath(); ctx.moveTo(t.x1, t.y1); ctx.lineTo(t.x2, t.y2); ctx.stroke();
    ctx.restore();
  }
}

function drawParticles() {
  ctx.save();
  for (const p of particles) {
    const a = clamp(p.life / (p.max * 0.65), 0, 1);
    if (p.shape === 'dust') {
      ctx.globalAlpha = 0.3 * a;
      ctx.fillStyle = p.color;
      ctx.beginPath();
      ctx.arc(p.x, p.y, p.size * (1.6 - 0.6 * a), 0, Math.PI * 2);
      ctx.fill();
      continue;
    }
    ctx.globalAlpha = a;
    ctx.fillStyle = p.color;
    ctx.save();
    ctx.translate(p.x, p.y);
    ctx.rotate(p.rot);
    if (p.shape === 'wing') {
      // 命中后飞散的青色蝴蝶状碎片
      ctx.shadowColor = 'rgba(80,230,250,0.85)';
      ctx.shadowBlur = 10;
      const s = p.size;
      ctx.beginPath();
      ctx.ellipse(-s * 0.52, -s * 0.10, s * 0.68, s * 0.36, -0.55, 0, Math.PI * 2);
      ctx.fill();
      ctx.beginPath();
      ctx.ellipse(s * 0.52, -s * 0.10, s * 0.68, s * 0.36, 0.55, 0, Math.PI * 2);
      ctx.fill();
      ctx.shadowBlur = 0;
      ctx.fillStyle = 'rgba(255,255,255,0.45)';
      ctx.beginPath();
      ctx.ellipse(-s * 0.46, -s * 0.16, s * 0.30, s * 0.13, -0.55, 0, Math.PI * 2);
      ctx.fill();
      ctx.beginPath();
      ctx.ellipse(s * 0.46, -s * 0.16, s * 0.30, s * 0.13, 0.55, 0, Math.PI * 2);
      ctx.fill();
    } else if (p.shape === 'line') {
      ctx.fillRect(-p.size * 1.6, -1, p.size * 3.2, 2);
    } else {
      ctx.fillRect(-p.size / 2, -p.size / 2, p.size, p.size);
    }
    ctx.restore();
  }
  ctx.restore();
  ctx.globalAlpha = 1;
}

function drawRings() {
  ctx.save();
  for (const r of rings) {
    const k = r.life / r.max;
    ctx.strokeStyle = 'rgba(' + r.rgb + ',' + (0.7 * k) + ')';
    ctx.lineWidth = r.lw * k + 0.5;
    ctx.beginPath();
    ctx.arc(r.x, r.y, r.r, 0, Math.PI * 2);
    ctx.stroke();
  }
  ctx.restore();
}

function drawCasings() {
  for (const c of casings) {
    const a = clamp(c.life / 0.4, 0, 1);
    ctx.save();
    ctx.globalAlpha = a;
    ctx.translate(c.x, c.y);
    ctx.rotate(c.rot);
    ctx.fillStyle = '#d9a441';
    ctx.fillRect(-4, -1.6, 8, 3.2);
    ctx.fillStyle = '#f3cc7a';
    ctx.fillRect(-4, -1.6, 8, 1.1);
    ctx.restore();
  }
  ctx.globalAlpha = 1;
}

function drawPopups() {
  ctx.save();
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  for (const p of popups) {
    const k = p.life / p.max;
    ctx.globalAlpha = clamp(k * 1.6, 0, 1);
    ctx.font = '700 ' + p.size + 'px ' + MONO;
    ctx.lineWidth = 4;
    ctx.strokeStyle = 'rgba(4,14,26,0.62)';
    ctx.strokeText(p.text, p.x, p.y);
    ctx.fillStyle = p.color;
    ctx.fillText(p.text, p.x, p.y);
  }
  ctx.restore();
  ctx.globalAlpha = 1;
}

/* ---------------- 渲染：第一人称武器（写实 viewmodel 贴图） ---------------- */
function drawGun() {
  if (!gunImg.complete || !gunImg.naturalWidth) return;
  const p = poseNow();
  ctx.save();
  ctx.translate(p.ox, p.oy);
  ctx.rotate(p.theta);
  ctx.scale(p.s, p.s);
  ctx.translate(-GUN_IMG.ax, -GUN_IMG.ay);

  // 落地软阴影：让写实贴图贴合场景光照
  ctx.save();
  ctx.shadowColor = 'rgba(6,10,18,0.46)';
  ctx.shadowBlur = 26;
  ctx.shadowOffsetY = 9;
  ctx.drawImage(gunImg, 0, 0, GUN_IMG.w, GUN_IMG.h);
  ctx.restore();
  ctx.restore();

  if (gun.muzzle) drawMuzzleFlash(gun.muzzle);
}

function drawMuzzleFlash(m) {
  const p = poseNow();
  const w = gunPoint(p, GUN_IMG.mx - 4, GUN_IMG.my);
  const k = clamp(m.life / m.max, 0, 1);
  const ang = Math.atan2(GUN_IMG.my - GUN_IMG.ry, GUN_IMG.mx - GUN_IMG.rx) + p.theta;
  ctx.save();
  ctx.translate(w.x, w.y);
  ctx.rotate(ang);
  ctx.globalCompositeOperation = 'lighter';
  const L = 150 * m.scale * p.s * (0.45 + 0.55 * k);

  // 彩虹色光晕（暖白核心 → 橙 → 粉 → 蓝紫）
  const halo = ctx.createRadialGradient(0, 0, L * 0.06, 0, 0, L * 2.3);
  halo.addColorStop(0, 'rgba(255,250,236,' + (0.95 * k) + ')');
  halo.addColorStop(0.14, 'rgba(255,212,152,' + (0.62 * k) + ')');
  halo.addColorStop(0.36, 'rgba(255,146,192,' + (0.32 * k) + ')');
  halo.addColorStop(0.60, 'rgba(132,198,255,' + (0.22 * k) + ')');
  halo.addColorStop(0.82, 'rgba(152,142,255,' + (0.10 * k) + ')');
  halo.addColorStop(1, 'rgba(120,160,255,0)');
  ctx.fillStyle = halo;
  ctx.beginPath(); ctx.arc(0, 0, L * 2.3, 0, Math.PI * 2); ctx.fill();

  // 枪口焰尖刺（沿枪管方向）
  const spikes = [
    [Math.PI, 1.0, 0.16],
    [Math.PI + 0.44, 0.55, 0.10],
    [Math.PI - 0.44, 0.55, 0.10],
    [Math.PI + 0.90, 0.30, 0.065],
    [Math.PI - 0.90, 0.30, 0.065]
  ];
  for (const [a, lf, hf] of spikes) {
    ctx.save();
    ctx.rotate(a + Math.sin(m.rot) * 0.14);
    const len = L * lf;
    ctx.fillStyle = 'rgba(255,214,150,' + (0.74 * k) + ')';
    ctx.beginPath();
    ctx.moveTo(0, 0); ctx.lineTo(len * 0.5, len * hf); ctx.lineTo(len, 0); ctx.lineTo(len * 0.5, -len * hf);
    ctx.closePath(); ctx.fill();
    ctx.fillStyle = 'rgba(255,250,238,' + (0.9 * k) + ')';
    ctx.beginPath();
    ctx.moveTo(0, 0); ctx.lineTo(len * 0.3, len * hf * 0.45); ctx.lineTo(len * 0.6, 0); ctx.lineTo(len * 0.3, -len * hf * 0.45);
    ctx.closePath(); ctx.fill();
    ctx.restore();
  }
  // 核心亮点
  ctx.fillStyle = 'rgba(255,248,230,' + (0.95 * k) + ')';
  ctx.beginPath(); ctx.arc(0, 0, 11 * m.scale * p.s, 0, Math.PI * 2); ctx.fill();
  ctx.restore();
}

/* ---------------- 渲染：HUD（Aim Lab 风格顶栏） / 准星 ---------------- */
function drawHUD(now) {
  ctx.save();
  const cx = W / 2;
  const hh = clamp(H * 0.056, 42, 56);
  const ty = clamp(H * 0.022, 10, 22);
  const cy = ty + hh / 2;
  const pw = clamp(W * 0.135, 150, 204);
  const gap = clamp(W * 0.022, 18, 30);
  const hw = clamp(W * 0.06, 66, 86);
  const lx = cx - hw - gap - pw, rx = cx + hw + gap;
  ctx.textBaseline = 'middle';

  const plateL = (x, y, w, h) => {
    ctx.beginPath();
    ctx.moveTo(x + h * 0.28, y);
    ctx.lineTo(x + w, y);
    ctx.lineTo(x + w - h * 0.24, y + h);
    ctx.lineTo(x + h * 0.28, y + h);
    ctx.lineTo(x, y + h / 2);
    ctx.closePath();
  };
  const plateR = (x, y, w, h) => {
    ctx.beginPath();
    ctx.moveTo(x + w - h * 0.28, y);
    ctx.lineTo(x, y);
    ctx.lineTo(x + h * 0.24, y + h);
    ctx.lineTo(x + w - h * 0.28, y + h);
    ctx.lineTo(x + w, y + h / 2);
    ctx.closePath();
  };
  const fillPlate = (pathFn, x, y, w, h) => {
    ctx.save();
    ctx.shadowColor = 'rgba(6,8,20,0.42)';
    ctx.shadowBlur = 16;
    ctx.shadowOffsetY = 5;
    pathFn(x, y, w, h);
    const g = ctx.createLinearGradient(0, y, 0, y + h);
    g.addColorStop(0, 'rgba(88,86,156,0.95)');
    g.addColorStop(0.55, 'rgba(62,61,120,0.95)');
    g.addColorStop(1, 'rgba(46,45,96,0.95)');
    ctx.fillStyle = g;
    ctx.fill();
    ctx.restore();
    pathFn(x, y, w, h);
    ctx.strokeStyle = 'rgba(192,194,246,0.42)';
    ctx.lineWidth = 1.2;
    ctx.stroke();
    ctx.save();
    pathFn(x, y, w, h);
    ctx.clip();
    ctx.fillStyle = 'rgba(255,255,255,0.09)';
    ctx.fillRect(x, y, w, h * 0.42);
    ctx.fillStyle = 'rgba(255,255,255,0.045)';
    for (let yy = y; yy < y + h; yy += 3) ctx.fillRect(x, yy, w, 1);
    ctx.restore();
  };
  const glowText = (fn) => {
    ctx.save();
    ctx.shadowColor = 'rgba(6,8,22,0.7)';
    ctx.shadowBlur = 8;
    ctx.shadowOffsetY = 2;
    fn();
    ctx.restore();
  };

  /* ---- 左牌：PTS 得分 ---- */
  fillPlate(plateL, lx, ty, pw, hh);
  ctx.textAlign = 'left';
  ctx.fillStyle = 'rgba(216,222,255,0.86)';
  ctx.font = '600 ' + Math.round(hh * 0.25) + 'px ' + DISPLAY;
  const ptsX = lx + hh * 0.46;
  ctx.fillText('PTS', ptsX, cy + 1);
  const ptsW = ctx.measureText('PTS').width;
  glowText(() => {
    ctx.fillStyle = '#ffffff';
    ctx.font = '700 ' + Math.round(hh * 0.50) + 'px ' + DISPLAY;
    ctx.fillText(String(Math.round(dispScore)), ptsX + ptsW + 10, cy + 2);
  });

  /* ---- 右牌：准确率 ---- */
  fillPlate(plateR, rx, ty, pw, hh);
  const acc = round.shots ? round.hits / round.shots : 1;
  const accPct = Math.round(acc * 100);
  ctx.textAlign = 'right';
  glowText(() => {
    ctx.fillStyle = '#ffffff';
    ctx.font = '700 ' + Math.round(hh * 0.50) + 'px ' + DISPLAY;
    ctx.fillText(accPct + ' %', rx + pw - hh * 0.46, cy + 2);
  });
  ctx.textAlign = 'left';
  ctx.fillStyle = 'rgba(216,222,255,0.86)';
  ctx.font = '600 ' + Math.round(hh * 0.25) + 'px ' + DISPLAY;
  ctx.fillText('ACC', rx + hh * 0.52, cy + 1);

  /* ---- 中央：倒计时六边形 ---- */
  const remain = Math.max(0, round.timeLeft);
  const low = remain < 8;
  const secs = Math.max(0, Math.ceil(remain));
  const tstr = Math.floor(secs / 60) + ':' + String(secs % 60).padStart(2, '0');
  ctx.save();
  ctx.beginPath();
  ctx.moveTo(cx - hw + 12, ty + 3);
  ctx.lineTo(cx + hw - 12, ty + 3);
  ctx.lineTo(cx + hw, cy);
  ctx.lineTo(cx + hw - 12, ty + hh - 3);
  ctx.lineTo(cx - hw + 12, ty + hh - 3);
  ctx.lineTo(cx - hw, cy);
  ctx.closePath();
  ctx.fillStyle = 'rgba(16,18,42,0.46)';
  ctx.fill();
  ctx.strokeStyle = low ? 'rgba(255,146,132,0.95)' : 'rgba(234,238,255,0.9)';
  ctx.lineWidth = 2.4;
  ctx.lineJoin = 'miter';
  ctx.stroke();
  ctx.restore();
  ctx.textAlign = 'center';
  glowText(() => {
    ctx.fillStyle = low ? '#ff9c8c' : '#ffffff';
    ctx.font = '700 ' + Math.round(hh * 0.52) + 'px ' + DISPLAY;
    ctx.fillText(tstr, cx, cy + 2);
  });

  /* ---- 倒计时进度条（顶栏下方） ---- */
  const bx = lx + hh * 0.22, bY = ty + hh + clamp(H * 0.008, 4, 7);
  const bwid = (rx + pw - hh * 0.22) - bx;
  ctx.fillStyle = 'rgba(8,10,24,0.5)';
  ctx.fillRect(bx, bY, bwid, 3);
  const frac = clamp(remain / ROUND_TIME, 0, 1);
  const pg = ctx.createLinearGradient(bx, 0, bx + bwid, 0);
  pg.addColorStop(0, low ? '#ff9282' : '#74e9f9');
  pg.addColorStop(1, low ? '#ff5f50' : '#c2f8ff');
  ctx.fillStyle = pg;
  ctx.fillRect(bx, bY, bwid * frac, 3);
  ctx.fillStyle = 'rgba(255,255,255,0.85)';
  ctx.fillRect(bx + bwid * frac - 1.5, bY - 2.5, 3, 8);

  /* ---- 左下：连击 + 词库 ---- */
  ctx.textAlign = 'left';
  ctx.textBaseline = 'alphabetic';
  const combo = round.combo;
  if (combo >= 2) {
    const ctxt = '×' + combo;
    ctx.save();
    ctx.shadowColor = 'rgba(4,10,22,0.78)';
    ctx.shadowBlur = 10;
    ctx.shadowOffsetY = 2;
    ctx.fillStyle = combo >= 8 ? '#9ff6ff' : '#ffffff';
    ctx.font = '700 ' + (ctxt.length > 2 ? 36 : 32) + 'px ' + DISPLAY;
    ctx.fillText(ctxt, 36, H - 58);
    ctx.restore();
    ctx.font = '700 ' + (ctxt.length > 2 ? 36 : 32) + 'px ' + DISPLAY;
    const cw = ctx.measureText(ctxt).width;
    ctx.fillStyle = 'rgba(222,240,255,0.88)';
    ctx.font = '600 12px ' + SANS;
    ctx.fillText('连击 · 得分加成 ' + (1 + Math.min(combo, 10) * 0.1).toFixed(1) + '×', 36 + cw + 10, H - 62);
  }
  ctx.save();
  ctx.shadowColor = 'rgba(4,10,22,0.6)';
  ctx.shadowBlur = 6;
  ctx.fillStyle = 'rgba(214,232,250,0.82)';
  ctx.font = '500 12px ' + SANS;
  ctx.fillText(BANKS[bankId].name + '词库 · ' + BANKS[bankId].tag, 38, H - 26);
  ctx.restore();

  /* ---- 右下：手枪与弹药 ---- */
  ctx.textAlign = 'right';
  ctx.fillStyle = 'rgba(214,232,250,0.76)';
  ctx.font = '600 11px ' + DISPLAY;
  ctx.fillText('GLOCK 17  //  9×19', W - 38, H - 92);
  for (let i = 0; i < MAG; i++) {
    const px = W - 38 - (MAG - i) * 7 + 3;
    ctx.fillStyle = i < gun.ammo
      ? (gun.reloading ? 'rgba(116,233,249,0.32)' : '#8cecf8')
      : 'rgba(255,255,255,0.16)';
    ctx.fillRect(px, H - 84, 4, 12);
  }
  glowText(() => {
    ctx.textAlign = 'right';
    ctx.fillStyle = 'rgba(222,236,252,0.64)';
    ctx.font = '600 20px ' + DISPLAY;
    ctx.fillText('/ ' + MAG, W - 38, H - 34);
    const subW = ctx.measureText('/ ' + MAG).width;
    ctx.fillStyle = gun.ammo <= 3 ? '#ff8c7d' : '#ffffff';
    ctx.font = '700 36px ' + DISPLAY;
    ctx.fillText(String(gun.ammo).padStart(2, '0'), W - 46 - subW, H - 34);
  });
  if (gun.reloading) {
    const pr = clamp(gun.reloadT / RELOAD_TIME, 0, 1);
    ctx.fillStyle = 'rgba(8,12,28,0.62)';
    ctx.fillRect(W - 158, H - 24, 120, 3);
    ctx.fillStyle = '#74e9f9';
    ctx.fillRect(W - 158, H - 24, 120 * pr, 3);
    ctx.fillStyle = 'rgba(160,240,252,0.95)';
    ctx.font = '600 11px ' + SANS;
    ctx.fillText('换弹中…', W - 38, H - 30);
  }

  ctx.restore();
}

function drawCrosshair() {
  const x = mouse.x, y = mouse.y;
  const gap = 4 + gun.bloom * 0.55;
  const L = 7, T = 2;
  ctx.save();
  ctx.lineCap = 'butt';
  ctx.strokeStyle = 'rgba(4,8,14,0.78)';
  ctx.lineWidth = T + 2;
  crossLines(x, y, gap, L);
  ctx.strokeStyle = paused ? 'rgba(205,214,226,0.7)' : 'rgba(248,252,255,0.96)';
  ctx.lineWidth = T;
  crossLines(x, y, gap, L);
  // 中心点
  ctx.fillStyle = 'rgba(4,8,14,0.78)';
  ctx.beginPath(); ctx.arc(x, y, 2.6, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = paused ? 'rgba(205,214,226,0.7)' : 'rgba(248,252,255,0.96)';
  ctx.beginPath(); ctx.arc(x, y, 1.5, 0, Math.PI * 2); ctx.fill();

  if (gun.reloading) {
    const pr = clamp(gun.reloadT / RELOAD_TIME, 0, 1);
    ctx.strokeStyle = 'rgba(116,233,249,0.95)';
    ctx.lineWidth = 2.4;
    ctx.beginPath();
    ctx.arc(x, y, 22, -Math.PI / 2, -Math.PI / 2 + pr * Math.PI * 2);
    ctx.stroke();
  }
  ctx.restore();
}
function crossLines(x, y, gap, L) {
  ctx.beginPath();
  ctx.moveTo(x - gap - L, y); ctx.lineTo(x - gap, y);
  ctx.moveTo(x + gap, y); ctx.lineTo(x + gap + L, y);
  ctx.moveTo(x, y - gap - L); ctx.lineTo(x, y - gap);
  ctx.moveTo(x, y + gap); ctx.lineTo(x, y + gap + L);
  ctx.stroke();
}

function drawHitmark() {
  if (hitMark.life <= 0) return;
  const k = hitMark.life / hitMark.max;
  const x = mouse.x, y = mouse.y;
  const s = 7 + (1 - k) * 9;
  ctx.save();
  ctx.lineCap = 'butt';
  ctx.strokeStyle = hitMark.good
    ? 'rgba(200,250,255,' + k + ')'
    : 'rgba(255,96,84,' + k + ')';
  ctx.lineWidth = 2.6;
  ctx.beginPath();
  ctx.moveTo(x - s, y - s); ctx.lineTo(x - s * 0.35, y - s * 0.35);
  ctx.moveTo(x + s, y - s); ctx.lineTo(x + s * 0.35, y - s * 0.35);
  ctx.moveTo(x - s, y + s); ctx.lineTo(x - s * 0.35, y + s * 0.35);
  ctx.moveTo(x + s, y + s); ctx.lineTo(x + s * 0.35, y + s * 0.35);
  ctx.stroke();
  ctx.restore();
}

/* ---------------- 主循环 ---------------- */
let lastT = performance.now();
function loop(now) {
  const dt = Math.min(0.04, Math.max(0, (now - lastT) / 1000));
  lastT = now;
  perf = now / 1000;
  update(dt);
  render(now);
  requestAnimationFrame(loop);
}

/* ---------------- 输入 ---------------- */
window.addEventListener('mousemove', (e) => {
  mouse.x = e.clientX;
  mouse.y = e.clientY;
});
canvas.addEventListener('mousedown', (e) => {
  if (e.button !== 0) return;
  if (screen === 'playing') {
    if (!Sound.ready()) Sound.init();
    tryFire();
  }
});
window.addEventListener('contextmenu', (e) => e.preventDefault());

function onOverlayClick(e) {
  const catBtn = e.target.closest('.cat-tab');
  if (catBtn) {
    const id = catBtn.dataset.cat;
    if (id && id !== activeCat) {
      const c = CATS.find((x) => x.id === id);
      if (c) {
        activeCat = id;
        const remembered = save.pick && save.pick[id];
        const ids = catBanks(c);
        if (!(remembered && ids.indexOf(remembered) >= 0)) bankId = ids[0];
        else bankId = remembered;
        save.bank = bankId;
        persist();
        Sound.ui();
        showMenu();
      }
    }
    return;
  }
  const bankBtn = e.target.closest('.bank-card');
  if (bankBtn) {
    pickBank(bankBtn.dataset.bank);
    Sound.ui();
    showMenu();
    return;
  }
  const wcard = e.target.closest('.wcard');
  if (wcard) {
    speak(wcard.dataset.en, wcard.dataset.say);
    return;
  }
  const btn = e.target.closest('button');
  if (!btn) return;
  if (btn.id) btn.blur();
  switch (btn.id) {
    case 'btn-start': startLearn(); break;
    case 'btn-fight': beginPlay(); break;
    case 'btn-again': startLearn(); break;
    case 'btn-retry': startRetry(); break;
    case 'btn-menu': Sound.ui(); showMenu(); break;
    case 'btn-resume': setPause(false); break;
    case 'btn-quit': endRound(); break;
  }
}
overlay.addEventListener('click', onOverlayClick);

window.addEventListener('keydown', (e) => {
  if (e.repeat) return;
  if (e.code === 'Space' || e.code === 'Enter') {
    e.preventDefault();
    if (screen === 'menu') startLearn();
    else if (screen === 'learn') beginPlay();
    else if (screen === 'result') startLearn();
    else if (screen === 'playing' && paused) setPause(false);
    return;
  }
  if (screen === 'playing') {
    if (e.code === 'KeyR') {
      if (!paused && !gun.reloading && gun.ammo < MAG) startReload();
    } else if (e.code === 'Escape') {
      setPause(!paused);
    }
  }
});

window.addEventListener('blur', () => {
  if (screen === 'playing' && !paused) setPause(true);
});

/* ---------------- 启动 ---------------- */
// 自动化测试用只读状态（不影响游戏）
window.__wsDebug = {
  state() {
    return {
      screen, paused, bankId, cat: activeCat,
      bankName: BANKS[bankId] ? BANKS[bankId].name : null,
      bankLang: BANKS[bankId] ? BANKS[bankId].lang : null,
      timeLeft: round ? round.timeLeft : null,
      score: round ? round.score : null,
      hits: round ? round.hits : null,
      shots: round ? round.shots : null,
      combo: round ? round.combo : null,
      bestCombo: round ? round.bestCombo : null,
      ammo: gun.ammo, reloading: gun.reloading,
      prompt: round && round.prompt ? round.prompt.en : null,
      promptZh: round && round.prompt ? round.prompt.zh : null,
      targets: targets.map((t) => ({
        en: t.en, zh: t.zh, isRound: t.isRound,
        x: t.x + t.w / 2, y: t.y + t.h / 2, w: t.w, h: t.h
      }))
    };
  },
  targetSize(text) { return targetSize(text); },
  muzzle(on) { gun.muzzle = on ? { life: 2, max: 2, rot: 0.6, scale: 1.15 } : null; return !!gun.muzzle; }
};

if (!save.pick || typeof save.pick !== 'object') save.pick = {};
bankId = save.bank && BANKS[save.bank] ? save.bank : (CATS.length ? catBanks(CATS[0])[0] : 'primary');
try {
  const qBank = new URLSearchParams(location.search).get('bank');
  if (qBank && BANKS[qBank]) bankId = qBank;
} catch (e) {}
activeCat = bankCat(bankId);
resize();
showMenu();
requestAnimationFrame(loop);

// 开发用：地址加 #play / #learn / #result 直接跳画面，方便调手感与排版
if (location.hash === '#play') {
  startLearn(); beginPlay();
} else if (location.hash === '#learn') {
  startLearn();
} else if (location.hash === '#result') {
  startLearn(); beginPlay();
  const ws = round.words;
  round.hits = 14; round.shots = 17; round.score = 1520; round.bestCombo = 8;
  round.wordStats[ws[0].en].c = 4;
  round.wordStats[ws[1].en].c = 3;
  round.wordStats[ws[2].en].c = 3; round.wordStats[ws[2].en].w = 2;
  round.wordStats[ws[3].en].c = 2;
  round.wordStats[ws[4].en].c = 2;
  endRound();
}
})();
