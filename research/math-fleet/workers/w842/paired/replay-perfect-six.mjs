import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {strict as assert} from 'node:assert';

function compare(left, right, label) {
  if (JSON.stringify(left) !== JSON.stringify(right)) throw Error(label);
}

function triangle(n) {
  return n * (n - 1) / 2;
}

function integers(n) {
  return Array.from({length: n}, (_, i) => i);
}

function affineColor(u, v) {
  if (u === 5) return 2 * v % 5;
  if (v === 5) return 2 * u % 5;
  return (u + v) % 5;
}

function checkSixVertices() {
  const losses = [0, 0, 0, 0, 1, 5, 10];
  for (const mask of integers(64)) {
    const vertices = integers(6).filter(i => (mask >> i) & 1);
    const colors = new Set();
    for (const v of vertices) {
      for (const u of vertices) {
        if (u < v) colors.add(affineColor(u, v));
      }
    }
    compare(triangle(vertices.length) - colors.size, losses[vertices.length], 'K6 loss');
  }
}

function rederiveArithmetic() {
  const realized = new Set();
  // For n >= 39, T(n) - 5n/3 > 666, and this lower bound increases.
  for (const n of integers(39)) {
    for (let a = 0; 4 * a <= n; a++) {
      for (let b = 0; 4 * a + 5 * b <= n; b++) {
        for (let e = 0; 4 * a + 5 * b + 6 * e <= n; e++) {
          realized.add(triangle(n) - a - 5 * b - 10 * e);
        }
      }
    }
  }
  const gaps = integers(667).filter(k => !realized.has(k));
  const targets = [...new Set(gaps.flatMap(k => [k + 1, k + 2]))].sort((x, y) => x - y);
  return {gaps, targets};
}

function checkLeanWitnesses(source, gaps) {
  const bracket = /private def witnesses : Array Nat := #\[([^\]]+)\]/.exec(source);
  if (!bracket) throw Error('Lean witness table not found');
  const words = bracket[1].match(/\d+/g).map(Number);
  compare(words.length, 667, 'Lean table length');
  function works(n, k, a, b) {
    const e = Math.floor(Math.max(0, triangle(n) - k - a - 5 * b) / 10);
    return 4 * a + 5 * b + 6 * e <= n && k + a + 5 * b + 10 * e === triangle(n);
  }
  for (const [k, word] of words.entries()) {
    if (!gaps.includes(k)) {
      compare(works(word >> 7, k, (word >> 3) % 16, word % 8), true, 'Lean positive ' + k);
    }
  }
  let excluded = 0;
  for (const k of gaps) for (const n of integers(33)) {
    for (const a of integers(9)) for (const b of integers(7)) {
      compare(works(n, k, a, b), false, 'Lean negative ' + k);
      excluded++;
    }
  }
  return excluded;
}

function prefixSpectrum(code, sizes) {
  // Each private color token has a least prefix in the product of class sizes.
  // A prefix contains the token exactly when it dominates that least prefix.
  const dims = sizes.map(n => n + 1);
  const stride = dims.map((_, i) => dims.slice(0, i).reduce((a, b) => a * b, 1));
  const cells = dims.reduce((a, b) => a * b, 1);
  const tokens = new Int32Array(cells);
  tokens[0] = 1; // The infinite tail always contains a baseline edge.
  function digit() {
    const answer = code % 3;
    code = Math.floor(code / 3);
    return answer;
  }
  for (const [j, size] of sizes.entries()) {
    const internal = digit();
    const tail = digit();
    if (internal === 1 && size >= 2) tokens[2 * stride[j]]++;
    if (internal === 2) {
      for (let v = 2; v <= size; v++) {
        for (let u = 1; u < v; u++) tokens[v * stride[j]]++;
      }
    }
    if (tail === 1 && size >= 1) tokens[stride[j]]++;
    if (tail === 2) {
      for (let v = 1; v <= size; v++) tokens[v * stride[j]]++;
    }
  }
  for (let i = 0; i < sizes.length; i++) for (let j = i + 1; j < sizes.length; j++) {
    const cross = digit();
    if (cross === 1 && sizes[i] && sizes[j]) tokens[stride[i] + stride[j]]++;
    if (cross === 2) {
      for (let u = 1; u <= sizes[i]; u++) for (let v = 1; v <= sizes[j]; v++) {
        tokens[u * stride[i] + v * stride[j]]++;
      }
    }
  }
  compare(code, 0, 'unrecognized mode digit');
  for (const [axis, step] of stride.entries()) for (let i = 0; i < cells; i++) {
    if (Math.floor(i / step) % dims[axis] !== 0) tokens[i] += tokens[i - step];
  }
  return {palette: new Set(tokens), full: tokens[cells - 1], cells};
}

function verify(data, lean) {
  checkSixVertices();
  const {gaps, targets} = rederiveArithmetic();
  compare(data.gaps, gaps, 'gap table');
  compare(data.targets, targets, 'shifted targets');
  const finiteNegativeTrials = checkLeanWitnesses(lean, gaps);
  const exceptional = [];
  for (const c of targets) for (const m of targets) {
    if (m < c && ![1, 2].some(h => gaps.includes(m - h) && !gaps.includes(c - h))) {
      exceptional.push([c, m]);
    }
  }
  compare(data.rows.map(row => row.slice(0, 2)), exceptional, 'all exceptional pairs');
  const cache = new Map();
  let twoClass = 0;
  let threeClass = 0;
  for (const [c, m, code, ...sizes] of data.rows) {
    if (![2, 3].includes(sizes.length)) throw Error('unexpected class count');
    if (sizes.length === 2) twoClass++;
    else threeClass++;
    const key = [code, ...sizes].join(',');
    if (!cache.has(key)) cache.set(key, prefixSpectrum(code, sizes));
    const {full, palette} = cache.get(key);
    compare(full, c, 'full color count');
    compare(palette.has(m), false, 'avoided count');
  }
  const templates = [...cache.values()];
  return {
    gaps: gaps.length, targets: targets.length, largestGap: gaps.at(-1),
    finitePositive: 667 - gaps.length, finiteNegativeTrials,
    finitePairs: exceptional.length, aboveTen: exceptional.filter(([c]) => c > 10).length,
    twoClass, threeClass, templates: cache.size,
    orbitRepresentatives: templates.reduce((count, t) => count + t.cells, 0),
    fullTokens: templates.reduce((count, t) => count + t.full, 0),
  };
}

const read = name => readFileSync(new URL(name, import.meta.url), 'utf8');
const sha256 = text => createHash('sha256').update(text).digest('hex');
const table = read('./perfect-six-witnesses.json');
const source = read('./PerfectSix.lean');
assert.equal(sha256(table), 'e41ca8b17e0fec851c7e628b93ed9267a9d183588973b93c3226bb756d37813c');
assert.equal(sha256(source), 'beab272c8feea9f3a6a3f33bbe9e8936fe640f5466a86e75235c92be9fa16596');
process.stdout.write(JSON.stringify(verify(JSON.parse(table), source), null, 2) + '\n');
