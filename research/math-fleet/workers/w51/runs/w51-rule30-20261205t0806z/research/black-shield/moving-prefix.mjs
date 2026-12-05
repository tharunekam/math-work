// Reproduce the transient and exact translation of the finite-prefix bounds.
// Run with Node 22 or newer, using "node moving-prefix.mjs".
const width = 18;
const size = 2 ** width;
const mask = size - 1;

function tick(word) {
  return (((word << 1) | 1) ^ (word | (word >>> 1))) >>> 0;
}

const delay = new Uint8Array(size);
const start = new Uint32Array(size + 1);
const edges = [];
for (let prefix = 0; prefix < size; prefix++) {
  let state = prefix;
  while ((state & 3) !== 2 && delay[prefix] < 9) {
    state = tick(state);
    delay[prefix]++;
  }
  if ((state & 3) !== 2) throw Error("two-cell bound failed");
  const extra = delay[prefix] + 2;
  const outputs = new Set();
  for (let tail = 0; tail < 2 ** extra; tail++) {
    let row = prefix + size * tail;
    for (let t = 0; t < delay[prefix]; t++) row = tick(row);
    outputs.add((row >>> 2) & mask);
  }
  start[prefix] = edges.length;
  for (const next of outputs) edges.push(next);
}
start[size] = edges.length;

let values = new Uint16Array(size);
let previous;
const bounds = [0];
for (let n = 1; n <= 17; n++) {
  const next = new Uint16Array(size);
  let maximum = 0;
  for (let x = 0; x < size; x++) {
    let worst = 0;
    for (let i = start[x]; i < start[x + 1]; i++) {
      worst = Math.max(worst, values[edges[i]]);
    }
    next[x] = delay[x] + worst;
    maximum = Math.max(maximum, next[x]);
  }
  values = next;
  bounds.push(maximum);
  if (n === 14) previous = values.slice();
}
for (let x = 0; x < size; x++) {
  if (values[x] !== previous[x] + 26) throw Error("translation failed at " + x);
}
console.log(JSON.stringify({width, edges: edges.length, bounds, period: 3, increment: 26}));
