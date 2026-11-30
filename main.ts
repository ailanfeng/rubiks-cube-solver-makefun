// Rubik's Cube solver: a two-phase (Kociemba-style) search written for this entry.
// For every cube it searches six views (three axes, each for the cube and its inverse), enumerating
// phase-1 maneuvers of growing length and closing each with a short phase-2 search, always looking for
// a solution strictly shorter than the best one so far. Work is budgeted by node count, never the clock,
// so two runs answer byte for byte the same.
// Local run: mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Total search nodes over the whole set (phase 1 + phase 2), shared out over the cubes.
const TOTAL_NODES = 1.8e8;
const PHASE2_CAP = 10;   // longest phase-2 tail tried
const MAX_SCRAMBLE = 18; // the generator's longest scramble

// ---------- cubie model (Kociemba's numbering; faces U R F D L B, move = face * 3 + power) ----------
const FACES = 'URFDLB';
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
// The whole-cube turn about the URF corner (carries the U axis to F and R in turn).
const ROT = { cp: [0, 4, 5, 1, 3, 7, 6, 2], co: [1, 2, 1, 2, 2, 1, 2, 1], ep: [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], eo: [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] };
const ident = () => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] });
function mul(a, b) {
  const r = ident();
  for (let i = 0; i < 8; i++) { r.cp[i] = a.cp[b.cp[i]]; r.co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[i] = a.ep[b.ep[i]]; r.eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return r;
}
function inv(a) {
  const r = ident();
  for (let i = 0; i < 8; i++) { r.cp[a.cp[i]] = i; r.co[a.cp[i]] = (3 - a.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[a.ep[i]] = i; r.eo[a.ep[i]] = a.eo[i]; }
  return r;
}
const same = (a, b) => a.cp.join() === b.cp.join() && a.co.join() === b.co.join() && a.ep.join() === b.ep.join() && a.eo.join() === b.eo.join();
const MOVE = [];
for (let f = 0; f < 6; f++) { let c = ident(); for (let p = 0; p < 3; p++) { c = mul(c, BASIC[f]); MOVE.push(c); } }
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

function fromFacelets(s) {
  const c = ident();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (o < 2 && s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    c.cp[i] = CC.indexOf(s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]]); c.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = EC.indexOf(a + b), o = 0;
    if (j < 0) { j = EC.indexOf(b + a); o = 1; }
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ---------- coordinates ----------
const C4 = [];
for (let n = 0; n <= 12; n++) { C4.push([1, 0, 0, 0, 0]); for (let k = 1; k <= 4; k++) C4[n][k] = n === 0 ? 0 : C4[n - 1][k - 1] + C4[n - 1][k]; }
function encPerm(a, n) {
  let x = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++; x = x * (n - i) + c; }
  return x;
}
function decPerm(x, n) {
  const d = new Array(n);
  for (let i = n - 1; i >= 0; i--) { d[i] = x % (n - i); x = (x / (n - i)) | 0; }
  const pool = []; for (let i = 0; i < n; i++) pool.push(i);
  const a = [];
  for (let i = 0; i < n; i++) a.push(pool.splice(d[i], 1)[0]);
  return a;
}
// Four labelled pieces (0..3) on twelve places, -1 elsewhere: comb(places) * 24 + rank(labels in place order).
function enc4(a) {
  let comb = 0, k = 0;
  const l = [0, 0, 0, 0];
  for (let p = 0; p < 12; p++) if (a[p] >= 0) { l[k] = a[p]; k++; comb += C4[p][k]; }
  return comb * 24 + encPerm(l, 4);
}
function dec4(x) {
  const a = new Array(12).fill(-1);
  let comb = (x / 24) | 0;
  const l = decPerm(x % 24, 4);
  for (let k = 4, p = 11; k >= 1; p--) if (C4[p][k] <= comb) { comb -= C4[p][k]; a[p] = l[k - 1]; k--; }
  return a;
}
const NT = 2187, NF = 2048, NS = 495, NE = 11880, NP = 40320;
const twistOf = (c) => { let x = 0; for (let i = 0; i < 7; i++) x = x * 3 + c.co[i]; return x; };
const flipOf = (c) => { let x = 0; for (let i = 0; i < 11; i++) x = x * 2 + c.eo[i]; return x; };
const e4Of = (c, base) => enc4(c.ep.map((e) => (e >= base && e < base + 4 ? e - base : -1)));

// move tables
const twistM = new Uint16Array(NT * 18), flipM = new Uint16Array(NF * 18), e4M = new Uint16Array(NE * 18);
const sliceM = new Uint16Array(NS * 18), cpM = new Uint16Array(NP * 18);
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const udM = new Uint16Array(NP * 10), spM = new Uint8Array(24 * 10);
const merge = new Uint16Array(1680 * 1680);
const SG = 494 * 24; // e4 base of the slice edges in their own layer

function buildMoveTables() {
  for (let x = 0; x < NT; x++) {
    const co = new Array(8); let t = x, s = 0;
    for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
    co[7] = (3 - (s % 3)) % 3;
    for (let m = 0; m < 18; m++) { const b = MOVE[m]; let y = 0; for (let i = 0; i < 7; i++) y = y * 3 + (co[b.cp[i]] + b.co[i]) % 3; twistM[x * 18 + m] = y; }
  }
  for (let x = 0; x < NF; x++) {
    const eo = new Array(12); let t = x, s = 0;
    for (let i = 10; i >= 0; i--) { eo[i] = t & 1; s ^= eo[i]; t >>= 1; }
    eo[11] = s;
    for (let m = 0; m < 18; m++) { const b = MOVE[m]; let y = 0; for (let i = 0; i < 11; i++) y = y * 2 + ((eo[b.ep[i]] + b.eo[i]) & 1); flipM[x * 18 + m] = y; }
  }
  const na = new Array(12);
  for (let x = 0; x < NE; x++) {
    const a = dec4(x);
    for (let m = 0; m < 18; m++) { const b = MOVE[m]; for (let i = 0; i < 12; i++) na[i] = a[b.ep[i]]; e4M[x * 18 + m] = enc4(na); }
  }
  for (let x = 0; x < NS; x++) for (let m = 0; m < 18; m++) sliceM[x * 18 + m] = (e4M[x * 24 * 18 + m] / 24) | 0;
  const n8 = new Array(8);
  for (let x = 0; x < NP; x++) {
    const a = decPerm(x, 8);
    for (let m = 0; m < 18; m++) { const b = MOVE[m]; for (let i = 0; i < 8; i++) n8[i] = a[b.cp[i]]; cpM[x * 18 + m] = encPerm(n8, 8); }
    for (let k = 0; k < 10; k++) { const b = MOVE[P2MOVES[k]]; for (let i = 0; i < 8; i++) n8[i] = a[b.ep[i]]; udM[x * 10 + k] = encPerm(n8, 8); }
    const u = new Array(12).fill(-1), d = new Array(12).fill(-1);
    for (let i = 0; i < 8; i++) { if (a[i] < 4) u[i] = a[i]; else d[i] = a[i] - 4; }
    merge[enc4(u) * 1680 + enc4(d)] = x;
  }
  for (let x = 0; x < 24; x++) for (let k = 0; k < 10; k++) spM[x * 10 + k] = e4M[(SG + x) * 18 + P2MOVES[k]] - SG;
}

// pruning tables: exact distances in the product of two coordinates
function bfs(n, start, next, nm) {
  const t = new Int8Array(n).fill(-1);
  t[start] = 0;
  for (let d = 0, found = true; found; d++) {
    found = false;
    for (let x = 0; x < n; x++) if (t[x] === d) for (let m = 0; m < nm; m++) { const y = next(x, m); if (t[y] < 0) { t[y] = d + 1; found = true; } }
  }
  return t;
}
let pTF, qCS, qUS;
function buildPruneTables() {
  pTF = bfs(NT * NF, 0, (x, m) => twistM[(x >> 11) * 18 + m] * NF + flipM[(x & 2047) * 18 + m], 18);
  qCS = bfs(NP * 24, 0, (x, k) => cpM[((x / 24) | 0) * 18 + P2MOVES[k]] * 24 + spM[(x % 24) * 10 + k], 10);
  qUS = bfs(NP * 24, 0, (x, k) => udM[((x / 24) | 0) * 10 + k] * 24 + spM[(x % 24) * 10 + k], 10);
}

// ---------- the exact phase-1 table ----------
// big[class * 2187 + twist] is the number of moves a (flip, slice, twist) state needs to reach the subgroup
// <U, D, R2, L2, F2, B2>, exact up to 9 and 10 for everything further (a lower bound there). The flip-slice
// coordinate is folded by the 16 symmetries that keep the U-D axis, so the table has 64430 * 2187 bytes.
const NFS = NS * NF, NCLS = 64430;
const classOf = new Uint16Array(NFS), symOf = new Uint8Array(NFS);
const twistConj = new Uint16Array(NT * 16);
let big;
function buildBig() {
  // the 16 symmetries as cubies; a mirrored corner orientation is 3..5
  const SF2 = { cp: [5, 4, 7, 6, 1, 0, 3, 2], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [6, 5, 4, 7, 2, 1, 0, 3, 9, 8, 11, 10], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  const SU4 = { cp: [3, 0, 1, 2, 7, 4, 5, 6], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10], eo: [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] };
  const SLR = { cp: [1, 0, 3, 2, 5, 4, 7, 6], co: [3, 3, 3, 3, 3, 3, 3, 3], ep: [2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  const smul = (a, b) => {
    const r = mul(a, b);
    for (let i = 0; i < 8; i++) {
      const x = a.co[b.cp[i]], y = b.co[i];
      let o;
      if (x < 3 && y < 3) o = (x + y) % 3;
      else if (x < 3) { o = x + y; if (o >= 6) o -= 3; }
      else if (y < 3) { o = x - y; if (o < 3) o += 3; }
      else { o = x - y; if (o < 0) o += 3; }
      r.co[i] = o;
    }
    return r;
  };
  const SYM = [];
  let a = ident();
  for (let f = 0; f < 2; f++) {
    let b = a;
    for (let u = 0; u < 4; u++) { SYM.push(b); SYM.push(smul(b, SLR)); b = smul(b, SU4); }
    a = smul(a, SF2);
  }
  const key = (c) => c.cp.join() + '|' + c.ep.join();
  const SINV = SYM.map((s) => SYM.find((t) => key(smul(s, t)) === key(ident())));
  for (let t = 0; t < NT; t++) {
    const c = ident(); let x = t, sum = 0;
    for (let i = 6; i >= 0; i--) { c.co[i] = x % 3; sum += c.co[i]; x = (x / 3) | 0; }
    c.co[7] = (3 - (sum % 3)) % 3;
    for (let s = 0; s < 16; s++) twistConj[t * 16 + s] = twistOf(smul(smul(SINV[s], c), SYM[s]));
  }
  const posOf = []; // slice comb -> its four places
  for (let x = 0; x < NS; x++) posOf.push(dec4(x * 24).map((v, p) => (v >= 0 ? p : -1)).filter((p) => p >= 0));
  const isSl = new Uint8Array(12), eo = new Uint8Array(12);
  const conjFS = (fs, s) => {
    const S = SYM[s], Sinv = SINV[s];
    const sl = (fs / NF) | 0; let fl = fs % NF, par = 0;
    isSl.fill(0); for (const p of posOf[sl]) isSl[p] = 1;
    for (let i = 10; i >= 0; i--) { eo[i] = fl & 1; par ^= eo[i]; fl >>= 1; }
    eo[11] = par;
    // R = S * (C * Sinv): place p of R holds the piece of C's place q = Sinv.ep[p]; a symmetry keeps slice edges
    // slice edges, and its own orientation term depends on the piece only through that.
    let comb = 0, k = 0, flip = 0;
    for (let p = 0; p < 12; p++) {
      const q = Sinv.ep[p];
      const slice = isSl[q];
      const o = (eo[q] + Sinv.eo[p] + (slice ? S.eo[8] : S.eo[0])) & 1;
      if (slice) { k++; comb += C4[p][k]; }
      if (p < 11) flip = flip * 2 + o;
    }
    return comb * NF + flip;
  };
  classOf.fill(65535);
  const repFS = new Int32Array(NCLS), stab = new Uint16Array(NCLS);
  let n = 0;
  for (let fs = 0; fs < NFS; fs++) {
    if (classOf[fs] !== 65535) continue;
    repFS[n] = fs;
    for (let s = 0; s < 16; s++) {
      const y = conjFS(fs, s);
      if (y === fs) stab[n] |= 1 << s;
      if (classOf[y] === 65535) { classOf[y] = n; symOf[y] = s; }
    }
    n++;
  }
  if (n !== NCLS) throw new Error('symmetry classes: ' + n);
  big = new Uint8Array(NCLS * NT).fill(10);
  const g = 494 * NF;
  big[classOf[g] * NT + twistConj[symOf[g]]] = 0;
  const tmc = new Uint16Array(18 * 16 * NT); // twist after move m, then seen through symmetry s
  for (let m = 0; m < 18; m++) for (let s2 = 0; s2 < 16; s2++) for (let t = 0; t < NT; t++) tmc[(m * 16 + s2) * NT + t] = twistConj[twistM[t * 18 + m] * 16 + s2];
  let has = new Uint8Array(NCLS), hasNext = new Uint8Array(NCLS);
  has[classOf[g]] = 1;
  const list = new Uint16Array(NT);
  for (let d = 0; d < 9; d++) {
    for (let c = 0; c < NCLS; c++) {
      if (!has[c]) continue;
      const base = c * NT;
      let cnt = 0;
      for (let t = 0; t < NT; t++) if (big[base + t] === d) list[cnt++] = t;
      const fl = repFS[c] % NF, sl = (repFS[c] / NF) | 0;
      for (let m = 0; m < 18; m++) {
        const y = sliceM[sl * 18 + m] * NF + flipM[fl * 18 + m];
        const c2 = classOf[y], s2 = symOf[y], b2 = c2 * NT, st = stab[c2], tb = (m * 16 + s2) * NT;
        let any = false;
        for (let i = 0; i < cnt; i++) {
          const t2 = tmc[tb + list[i]];
          if (big[b2 + t2] === 10) {
            big[b2 + t2] = d + 1; any = true;
            if (st !== 1) for (let s = 1; s < 16; s++) if ((st >> s) & 1) { const t3 = twistConj[t2 * 16 + s]; if (big[b2 + t3] === 10) big[b2 + t3] = d + 1; }
          }
        }
        if (any) hasNext[c2] = 1;
      }
    }
    const tmp = has; has = hasNext; hasNext = tmp; hasNext.fill(0);
  }
}

// ---------- search ----------
// allowed next moves after a move of face f (6 = none yet): never the same face, opposite faces only as U D, R L, F B
const NEXT1 = [], NEXT2 = [];
for (let f = 0; f <= 6; f++) {
  const a = [], b = [];
  for (let m = 0; m < 18; m++) { const g = (m / 3) | 0; if (g !== f && (f === 6 || g !== f - 3)) a.push(m); }
  for (let k = 0; k < 10; k++) { const g = (P2MOVES[k] / 3) | 0; if (g !== f && (f === 6 || g !== f - 3)) b.push(k); }
  NEXT1.push(new Uint8Array(a)); NEXT2.push(new Uint8Array(b));
}
const IS_H = new Uint8Array(18); for (const m of P2MOVES) IS_H[m] = 1;

const mv = new Uint8Array(40);           // phase-1 moves of the current path
const cpS = new Uint16Array(40), uS = new Uint16Array(40), dS = new Uint16Array(40), sS = new Uint16Array(40);
let valid = 0;                           // deepest level whose cpS/uS/dS/sS are current
const mv2 = new Uint8Array(40);
let nodes = 0, limit = 0, stop = false;
let best = 99, bestMoves = null, curView = 0, tail = 0, found = false;

function phase2(cp, ud, sp, togo, last, depth) {
  if (togo === 0) return cp === 0 && ud === 0 && sp === 0;
  const nx = NEXT2[last];
  for (let i = 0; i < nx.length; i++) {
    const k = nx[i];
    const c2 = cpM[cp * 18 + P2MOVES[k]], u2 = udM[ud * 10 + k], s2 = spM[sp * 10 + k];
    nodes++;
    if (qCS[c2 * 24 + s2] >= togo || qUS[u2 * 24 + s2] >= togo) continue;
    mv2[depth] = P2MOVES[k];
    if (phase2(c2, u2, s2, togo - 1, (P2MOVES[k] / 3) | 0, depth + 1)) return true;
  }
  return false;
}

function leaf(d1, last) {
  let max2 = best - 1 - d1;
  if (max2 > tail) max2 = tail;
  if (max2 < 0) return;
  for (let k = valid; k < d1; k++) {
    const m = mv[k];
    cpS[k + 1] = cpM[cpS[k] * 18 + m]; uS[k + 1] = e4M[uS[k] * 18 + m]; dS[k + 1] = e4M[dS[k] * 18 + m]; sS[k + 1] = e4M[sS[k] * 18 + m];
  }
  valid = d1;
  const cp = cpS[d1], sp = sS[d1] - SG, ud = merge[uS[d1] * 1680 + dS[d1]];
  let h = qCS[cp * 24 + sp]; const h2 = qUS[ud * 24 + sp]; if (h2 > h) h = h2;
  for (let len = h; len <= max2; len++) {
    if (phase2(cp, ud, sp, len, last, 0)) {
      best = d1 + len;
      tail = best - 1 - d1; if (tail < 0) found = true; // nothing shorter can end at this phase-1 length
      bestMoves = { view: curView, moves: Array.from(mv.subarray(0, d1)).concat(Array.from(mv2.subarray(0, len))) };
      return;
    }
  }
}

// Phase 1 searches one axis: its (twist, flip, slice) must reach the subgroup in exactly `togo` moves. The same
// coordinates of the other two axes bound the whole rest of the solution (togo + tail); they are only looked at
// near the bottom of the tree, so they are kept per level in oS and brought up to date when needed.
const oS = new Uint16Array(40 * 6);
let validO = 0;
function phase1(tw, fl, sl, togo, last, depth) {
  const nx = NEXT1[last];
  const rest = togo - 1;
  const cross = rest + tail;
  let tw1 = 0, fl1 = 0, sl1 = 0, tw2 = 0, fl2 = 0, sl2 = 0;
  if (cross < 10) {
    for (let k = validO; k < depth; k++) {
      const ma = MAP1[mv[k]], mb = MAP2[mv[k]], o = k * 6;
      oS[o + 6] = twistM[oS[o] * 18 + ma]; oS[o + 7] = flipM[oS[o + 1] * 18 + ma]; oS[o + 8] = sliceM[oS[o + 2] * 18 + ma];
      oS[o + 9] = twistM[oS[o + 3] * 18 + mb]; oS[o + 10] = flipM[oS[o + 4] * 18 + mb]; oS[o + 11] = sliceM[oS[o + 5] * 18 + mb];
    }
    if (validO < depth) validO = depth;
    const o = depth * 6;
    tw1 = oS[o]; fl1 = oS[o + 1]; sl1 = oS[o + 2]; tw2 = oS[o + 3]; fl2 = oS[o + 4]; sl2 = oS[o + 5];
  }
  for (let i = 0; i < nx.length; i++) {
    const m = nx[i];
    const t2 = twistM[tw * 18 + m], f2 = flipM[fl * 18 + m];
    nodes++;
    if (pTF[(t2 << 11) | f2] > rest) continue;
    const s2 = sliceM[sl * 18 + m];
    let fs = s2 * NF + f2;
    if (big[classOf[fs] * NT + twistConj[t2 * 16 + symOf[fs]]] > rest) continue;
    if (cross < 10) {
      const ma = MAP1[m], mb = MAP2[m];
      const ta = twistM[tw1 * 18 + ma], fa = flipM[fl1 * 18 + ma], tb = twistM[tw2 * 18 + mb], fb = flipM[fl2 * 18 + mb];
      if (pTF[(ta << 11) | fa] > cross || pTF[(tb << 11) | fb] > cross) continue;
      fs = sliceM[sl1 * 18 + ma] * NF + fa;
      if (big[classOf[fs] * NT + twistConj[ta * 16 + symOf[fs]]] > cross) continue;
      fs = sliceM[sl2 * 18 + mb] * NF + fb;
      if (big[classOf[fs] * NT + twistConj[tb * 16 + symOf[fs]]] > cross) continue;
    }
    if (depth < valid) valid = depth;
    if (depth < validO) validO = depth;
    mv[depth] = m;
    if (rest === 0) {
      if (IS_H[m] === 0) { leaf(depth + 1, (m / 3) | 0); if (found) return; }
    } else {
      phase1(t2, f2, s2, rest, (m / 3) | 0, depth + 1);
      if (found || stop) return;
    }
    if (nodes > limit && best < 99) { stop = true; return; }
  }
}

// ---------- views: three axes, each for the cube and its inverse ----------
const ROTS = [ident(), ROT, mul(ROT, ROT)];
const VIEWMAP = []; // VIEWMAP[r][m]: the move on the cube as given that move m of rotation r stands for
for (let r = 0; r < 3; r++) {
  const map = [];
  for (let m = 0; m < 18; m++) { const x = mul(mul(ROTS[r], MOVE[m]), inv(ROTS[r])); map.push(MOVE.findIndex((y) => same(x, y))); }
  VIEWMAP.push(map);
}

// MAP1[m], MAP2[m]: move m as the cube turned once or twice about URF sees it
const MAP1 = new Uint8Array(18), MAP2 = new Uint8Array(18);
for (let m = 0; m < 18; m++) {
  const x1 = mul(mul(inv(ROTS[1]), MOVE[m]), ROTS[1]), x2 = mul(mul(inv(ROTS[2]), MOVE[m]), ROTS[2]);
  MAP1[m] = MOVE.findIndex((y) => same(x1, y)); MAP2[m] = MOVE.findIndex((y) => same(x2, y));
}
const p1coords = (c) => {
  const tw = twistOf(c), fl = flipOf(c), sl = (e4Of(c, 8) / 24) | 0, fs = sl * NF + fl;
  return { tw, fl, sl, h: big[classOf[fs] * NT + twistConj[tw * 16 + symOf[fs]]] };
};

// One pass: every phase-1 maneuver of exactly d1 moves in each view, closed by a phase-2 tail that keeps the
// whole solution under the best length so far and at most capT moves.
function pass(views, d1, capT) {
  tail = Math.min(best - 1, capT) - d1;
  if (tail > PHASE2_CAP) tail = PHASE2_CAP;
  found = tail < 0;
  for (let v = 0; v < 6 && !stop && !found; v++) {
    const w = views[v], T = d1 + tail;
    if (w.a.h > d1 || w.b.h > T || w.e.h > T) continue;
    curView = v; valid = 0; validO = 0;
    cpS[0] = w.cp; uS[0] = w.u; dS[0] = w.d; sS[0] = w.s;
    oS[0] = w.b.tw; oS[1] = w.b.fl; oS[2] = w.b.sl; oS[3] = w.e.tw; oS[4] = w.e.fl; oS[5] = w.e.sl;
    if (d1 === 0) leaf(0, 6);
    else phase1(w.a.tw, w.a.fl, w.a.sl, d1, 6, 0);
  }
}

function solve(cube) {
  const views = [];
  for (let v = 0; v < 6; v++) {
    const r = ROTS[v >> 1];
    let c = mul(mul(inv(r), cube), r);
    if (v & 1) c = inv(c);
    const a = p1coords(c), b = p1coords(mul(mul(inv(ROTS[1]), c), ROTS[1])), e = p1coords(mul(mul(inv(ROTS[2]), c), ROTS[2]));
    views.push({ a, b, e, cp: encPerm(c.cp, 8), u: e4Of(c, 0), d: e4Of(c, 4), s: e4Of(c, 8) });
  }
  best = 99; bestMoves = null; stop = false;
  // 1. any solution; 2. a short plain descent (always one move under the best), so a hard cube still gets a decent
  // answer; 3. the main search, for solutions of at most MAX_SCRAMBLE moves only: the scramble's inverse is one.
  const full = limit;
  for (let d1 = 0; best === 99; d1++) pass(views, d1, 98);
  limit = nodes + full * 0.15;
  for (let d1 = 0; d1 < best && !stop; d1++) pass(views, d1, 98);
  limit = full; stop = false;
  for (let d1 = 0; d1 < best && !stop; d1++) pass(views, d1, MAX_SCRAMBLE);
  // back to moves on the cube as given
  let out = bestMoves.moves.map((m) => VIEWMAP[bestMoves.view >> 1][m]);
  if (bestMoves.view & 1) out = out.reverse().map((m) => m - (m % 3) + (2 - (m % 3)));
  let chk = cube;
  for (const m of out) chk = mul(chk, MOVE[m]);
  if (!same(chk, ident())) throw new Error('internal error: the answer does not solve the cube');
  return out;
}

buildMoveTables();
buildPruneTables();
buildBig();

const ids = readdirSync(I).sort();
let used = 0;
for (let n = 0; n < ids.length; n++) {
  const id = ids[n];
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  nodes = 0; limit = (TOTAL_NODES - used) / (ids.length - n);
  const moves = solve(cube);
  used += nodes;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
