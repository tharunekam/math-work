import assert from "node:assert/strict";
import { createHash } from "node:crypto";

function random32(state) {
  state.value ^= state.value << 13;
  state.value ^= state.value >>> 17;
  state.value ^= state.value << 5;
  return state.value >>> 0;
}

function randomBits(state, width) {
  let result = 0n;
  for (let n = 0; n < width; n += 32) result |= BigInt(random32(state)) << BigInt(n);
  return result & ((1n << BigInt(width)) - 1n);
}

function firstWitness(seed, word, p, start, horizon) {
  let row = seed;
  const extent = (1n << BigInt(start + horizon + 1)) - 1n;
  for (let t = 0; t < start + horizon; t++) {
    const black = (word >>> (t % p)) & 1;
    const next = (word >>> ((t + 1) % p)) & 1;
    if (t >= start && black && Number(row & 1n) === next) return t;
    row = ((row >> 1n) ^ (row | ((row << 1n) | BigInt(black)))) & extent;
  }
  return -1;
}

function example(p, prefixWidth, state) {
  const m = Math.ceil(Math.log2(2 * p));
  const start = (Math.floor(prefixWidth / p) + 1) * p;
  const horizon = m * p;
  const prefix = randomBits(state, prefixWidth);
  const words = 1 << p;
  caseSearch: for (let attempt = 1; ; attempt++) {
    const tail = randomBits(state, horizon);
    const seed = prefix | (tail << BigInt(start));
    const times = [];
    const distribution = new Array(horizon).fill(0);
    for (let word = 1; word < words; word++) {
      const first = firstWitness(seed, word, p, start, horizon);
      if (first < 0) continue caseSearch;
      times.push(first);
      distribution[first - start]++;
    }
    assert.equal(distribution.reduce((a, b) => a + b, 0), words - 1);
    return {
      period: p, prefixWidth, prefixHex: prefix.toString(16), start, horizon, attempts: attempt,
      extensionHex: tail.toString(16), finiteSeedHex: seed.toString(16), nonzeroWords: words - 1,
      firstWitnessDistribution: distribution,
      firstWitnessDigest: createHash("sha256").update(JSON.stringify(times)).digest("hex"),
    };
  }
}

const cases = [[3, 13], [5, 18], [8, 21], [12, 31], [16, 47]];
const state = { value: 395097128 };
console.log(JSON.stringify(cases.map(([p, q]) => example(p, q, state)), null, 2));
