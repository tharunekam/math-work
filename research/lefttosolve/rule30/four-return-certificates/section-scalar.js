'use strict';

// Replay a spatial column with ordinary small integers at each tick.
function children(west, lag, observations) {
  const horizon = lag * observations;
  const out = new Uint8Array(horizon + 1);
  let a = 0;
  let b = 0;
  for (let t = 1; t <= horizon; ++t) {
    const oldA = west[t - 1] >> 1;
    const oldB = west[t - 1] & 1;
    a ^= oldA | oldB;
    b ^= a | oldB;
    if (t % lag === 0 && a) return [];
    out[t] = 2 * a + b;
  }
  return [out, out.map(pair => pair ^ 1)];
}

function treeWidth(lag, observations, expectedCeiling = 72) {
  const start = new Uint8Array(lag * observations + 1).fill(1);
  const todo = [[start, 1]];
  let max = 0;
  while (todo.length) {
    const [west, width] = todo.pop();
    max = Math.max(max, width);
    if (width > expectedCeiling) throw new Error('A branch exceeded the proposed finite ceiling.');
    for (const child of children(west, lag, observations)) todo.push([child, width + 1]);
  }
  return max + 1;
}

function liveFour() {
  const lag = 4;
  const inputs = [];
  const next = [];
  const known = new Map();
  function intern(v) {
    const k = Array.from(v).join('');
    if (known.has(k)) return known.get(k);
    known.set(k, inputs.length);
    inputs.push(v);
    return inputs.length - 1;
  }
  intern(new Uint8Array(9).fill(1));
  for (let i = 0; i < inputs.length; ++i) next.push(children(inputs[i], lag, 2).map(intern));
  let live = new Set(inputs.map((_, i) => i));
  while (true) {
    const smaller = new Set([...live].filter(i => next[i].some(j => live.has(j))));
    if (smaller.size === live.size) break;
    live = smaller;
  }
  const at = new Map();
  const symbols = [];
  let i = 0;
  while (!at.has(i)) {
    at.set(i, symbols.length);
    const possible = [0, 1].filter(bit => live.has(next[i][bit]));
    if (possible.length !== 1) throw new Error('The infinite continuation is ambiguous.');
    symbols.push(possible[0]);
    i = next[i][possible[0]];
  }
  return {reachable: inputs.length, live: live.size,
    prefix: '1' + symbols.slice(0, at.get(i)).join(''),
    repeat: symbols.slice(at.get(i)).join('')};
}

function pulseOrbitSeven() {
  let a = Array(7).fill(0);
  let b = [1,0,0,0,0,0,0];
  let period = 0;
  const whiteWords = [];
  do {
    if (a.every(x => x === 0)) whiteWords.push([period,
      b.reduce((word, bit, i) => word + bit * 2 ** i, 0)]);
    const nextA = a.map((bit, i) => bit ^ (i ? (a[i-1] | b[i-1]) : 0));
    b = b.map((bit, i) => bit ^ (nextA[i] | (i ? b[i-1] : 0)));
    a = nextA;
    ++period;
    if (period > 16384) throw new Error('The seven-site orbit did not close.');
  } while (a.some(Boolean) || b[0] !== 1 || b.slice(1).some(Boolean));
  return {period, whiteWords};
}

function physicalFour(sites) {
  const a0 = Array(sites).fill(0);
  const b0 = Array(sites).fill(0);
  b0[0] = 1;
  let a = a0;
  let b = b0;
  const white = [];
  do {
    white.push(a.every(bit => bit === 0));
    const nextA = a.map((bit, i) => bit ^ (i ? a[i-1] | b[i-1] : 0));
    b = b.map((bit, i) => bit ^ (nextA[i] | (i ? b[i-1] : 0)));
    a = nextA;
  } while (a.some(Boolean) || b.some((bit,i) => bit !== b0[i]));
  return {sites, period: white.length,
    starts: white.flatMap((ok,t) => ok && white[(t+4)%white.length] &&
      white[(t+8)%white.length] ? [t] : [])};
}

module.exports = {treeWidth, liveFour, pulseOrbitSeven, physicalFour};
