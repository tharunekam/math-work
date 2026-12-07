// Exhaustive finite Rule 30 check using a scalar eastern strip. No packages required.
import assert from "node:assert/strict";
import fs from "node:fs";

const witnesses = [
  {
    "p": 1,
    "west": 8,
    "word": 1,
    "positions": [
      -6,
      -4,
      -2,
      0,
      1,
      5,
      7
    ]
  },
  {
    "p": 2,
    "west": 22,
    "word": 2,
    "positions": [
      -15,
      -8,
      -1,
      6,
      8,
      10,
      11,
      12,
      14,
      18,
      19,
      21
    ]
  },
  {
    "p": 3,
    "west": 17,
    "word": 2,
    "positions": [
      -15,
      -10,
      -2,
      1,
      2,
      4,
      8,
      9,
      10,
      12,
      16
    ]
  },
  {
    "p": 4,
    "west": 28,
    "word": 11,
    "positions": [
      -21,
      -14,
      -7,
      0,
      2,
      4,
      6,
      8,
      10,
      12,
      14,
      16,
      18,
      20,
      22,
      24,
      26
    ]
  },
  {
    "p": 5,
    "west": 20,
    "word": 22,
    "positions": [
      -14,
      -9,
      -4,
      1,
      3,
      4,
      6,
      10,
      11,
      13,
      15,
      17,
      19
    ]
  },
  {
    "p": 6,
    "west": 22,
    "word": 40,
    "positions": [
      -17,
      -11,
      -1,
      1,
      2,
      4,
      5,
      6,
      8,
      11,
      12,
      14,
      16,
      18,
      20
    ]
  },
  {
    "p": 7,
    "west": 23,
    "word": 102,
    "positions": [
      -15,
      -14,
      -6,
      1,
      4,
      6,
      8,
      10,
      12,
      14,
      16,
      18,
      20,
      22
    ]
  },
  {
    "p": 8,
    "west": 30,
    "word": 236,
    "positions": [
      -19,
      -12,
      -10,
      2,
      4,
      5,
      7,
      9,
      14,
      16,
      17,
      18,
      20,
      22,
      25,
      26,
      28
    ]
  },
  {
    "p": 9,
    "west": 26,
    "word": 200,
    "positions": [
      -6,
      -4,
      -2,
      2,
      4,
      5,
      7,
      11,
      12,
      14,
      16,
      17,
      19,
      23,
      25
    ]
  }
];

function sparseSeeds(width) {
  const result = [0];
  for (let i = 0; i < width; i++) {
    result.push(2 ** i);
    for (let j = 0; j < i; j++) {
      result.push(2 ** i + 2 ** j);
      for (let k = 0; k < j; k++) result.push(2 ** i + 2 ** j + 2 ** k);
    }
  }
  return result;
}

function nextStrip(width, state, wall, exterior) {
  let result = 0;
  for (let i = 0; i < width; i++) {
    const left = i === 0 ? wall : (state >> (i - 1)) & 1;
    const center = (state >> i) & 1;
    const right = i + 1 === width ? exterior : (state >> (i + 1)) & 1;
    result |= (left ^ (center | right)) << i;
  }
  return result;
}

function tables() {
  return Array.from({length: 2}, (_, wall) =>
    Array.from({length: 2}, (_, requiredRight) =>
      Array.from({length: 256}, (_, sourceMask) => {
        let mask = 0;
        for (let r = 0; r < 8; r++) {
          if (!((sourceMask >>> r) & 1)) continue;
          if (!wall && (r & 1) !== requiredRight) continue;
          for (const e of [0, 1]) mask |= 1 << nextStrip(3, r, wall, e);
        }
        return mask;
      })
    )
  );
}

// At time t the nearest western cell depends only on initial western indices 0..t.
// Losing bits beyond the 32-bit word cannot affect any observation through age 29.
function westStep(x, c) {
  return ((x >>> 1) ^ (x | (x << 1) | c)) >>> 0;
}

function wideFailure(width, input, seed) {
  let row = seed;
  let live = new Set(Array.from({length: 2 ** width}, (_, i) => i));
  for (let t = 0; t + 1 < input.length; t++) {
    const c = input[t], next = input[t + 1], v = row & 1;
    const states = new Set();
    for (const s of live) {
      if ((v ^ (c | (s & 1))) !== next) continue;
      for (const e of [0, 1]) states.add(nextStrip(width, s, c, e));
    }
    if (!states.size) return t;
    live = states;
    row = westStep(row, c);
  }
  return null;
}

function physicalWitness({p, west, word, positions}) {
  const occupied = new Set(positions);
  let row = Array.from({length: 2 * west + 1}, (_, i) => Number(occupied.has(i - west)));
  const trace = [];
  for (let t = 0; t <= west; t++) {
    trace.push(row[west - t]);
    row = row.slice(1, -1).map((x, i) => row[i] ^ (x | row[i + 2]));
  }
  assert.equal(positions.filter(i => -west <= i && i < 0).length, 3);
  assert.ok(trace.slice(0, -1).every((x, t) => x === ((word >>> (t % p)) & 1)));
  assert.notEqual(trace[west], (word >>> (west % p)) & 1);
  return trace.join("");
}

function checkPeriod(p, west, transitions) {
  const seeds = sparseSeeds(west), exceptions = [];
  const failures = Array(west).fill(0);
  let pairs = 0, steps = 0;
  for (let word = 1; word < 2 ** p; word++) {
    const input = Array.from({length: west + 1}, (_, t) => (word >>> (t % p)) & 1);
    for (const seed of seeds) {
      pairs++;
      let mask = 255, row = seed;
      for (let t = 0; t < west; t++) {
        steps++;
        const c = input[t], next = input[t + 1], v = row & 1;
        mask = c && (v ^ 1) !== next ? 0 : transitions[c][v ^ next][mask];
        if (!mask) {
          failures[t]++;
          break;
        }
        row = westStep(row, c);
      }
      if (!mask) continue;
      const age = wideFailure(8, input, seed);
      assert.notEqual(age, null);
      exceptions.push({word, seed, age});
    }
  }
  assert.equal(failures.reduce((x, y) => x + y, 0) + exceptions.length, pairs);
  return {p, west, seeds: seeds.length, pairs, steps, failures, exceptions};
}

const transitions = tables();
const results = witnesses.map(w => ({...checkPeriod(w.p, w.west, transitions),
  witness_word: w.word, witness_ones: w.positions, witness_trace: physicalWitness(w)}));
const uniform = Array.from({length: 9}, (_, i) => checkPeriod(i + 1, 30, transitions));
const output = JSON.stringify({results, uniform}, null, 2) + "\n";
if (process.argv[2]) assert.equal(output, fs.readFileSync(process.argv[2], "utf8"));
else process.stdout.write(output);
