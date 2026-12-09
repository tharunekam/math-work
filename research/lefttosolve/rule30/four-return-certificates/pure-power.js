"use strict";

const clocked = require("./clocked-four-return.js");

// Site zero is the low bit. Temporal masks include ticks 0 through 3*lag.
function xorPrefix(bits, limit, mask, stride) {
  for (let offset = stride; offset <= limit; offset *= 2) {
    bits = (bits ^ (bits << BigInt(offset))) & mask;
  }
  return bits;
}

function directWitness(lag, sites, startingB) {
  const spaceMask = (1n << BigInt(sites)) - 1n;
  let a = 0n;
  let b = startingB;
  for (let tick = 1; tick <= 3 * lag; tick++) {
    a = (a ^ ((a | b) << 1n)) & spaceMask;
    b = (b ^ (a | (b << 1n))) & spaceMask;
    if (tick % lag === 0 && a !== 0n) {
      throw new Error("Extremal word failed direct spatial replay.");
    }
  }
}

function splitTrace(lag) {
  const ticks = 3 * lag;
  const mask = (1n << BigInt(ticks + 1)) - 1n;
  const tests = [lag, 2 * lag, ticks].reduce((z, t) => z | (1n << BigInt(t)), 0n);
  const pending = [{a: 0n, b: mask, sites: 1, word: 1n}];
  const counts = [];
  let witness = 1n;
  while (pending.length) {
    const {a, b, sites, word} = pending.pop();
    if (sites > counts.length) {
      counts.push(0);
      witness = word;
    }
    counts[sites - 1]++;
    const nextA = xorPrefix(((a | b) << 1n) & mask, ticks, mask, 1);
    if (nextA & tests) continue;
    const nextB = xorPrefix((nextA | (b << 1n)) & mask, ticks, mask, 1);
    const newSite = 1n << BigInt(sites);
    pending.push({a: nextA, b: nextB, sites: sites + 1, word});
    pending.push({a: nextA, b: nextB ^ mask, sites: sites + 1, word: word | newSite});
  }
  directWitness(lag, counts.length, witness);
  return {counts, witness: witness.toString(16)};
}

// Keep A(t) in bit 2t and B(t) in 2t+1. The same DFS may now track
// initial choices without reconstructing words, supplying a second count.
function interleavedTrace(lag, prefix = null) {
  const ticks = 3 * lag;
  const even = ((1n << BigInt(2 * (ticks + 1))) - 1n) / 3n;
  const mask = 3n * even;
  const tests = [lag, 2 * lag, ticks].reduce((z, t) => z | (1n << BigInt(2 * t)), 0n);
  const pending = [[1, 2n * even]];
  const counts = [];
  while (pending.length) {
    const [sites, trace] = pending.pop();
    counts[sites - 1] = (counts[sites - 1] || 0) + 1;
    const forcing = (trace | (trace >> 1n)) & even;
    const a = xorPrefix((forcing << 2n) & even, 2 * ticks, mask, 2);
    if (a & tests) continue;
    const b = xorPrefix((a | (trace << 1n)) & even, 2 * ticks, mask, 2);
    const child = a | (b << 1n);
    const fixed = prefix && sites < prefix.width;
    const chosen = fixed && ((prefix.word >> BigInt(sites)) & 1n) !== 0n;
    if (!fixed || !chosen) pending.push([sites + 1, child]);
    if (!fixed || chosen) pending.push([sites + 1, child ^ (2n * even)]);
  }
  return counts;
}

function run(rank) {
  const lag = 2 ** rank;
  let counts, witness;
  if (rank < 16) {
    ({counts, witness} = splitTrace(lag));
  } else {
    const result = clocked.search(rank);
    clocked.spatialVerify(result);
    counts = result.exactWordCountsByWidth;
    witness = result.widestSurvivingWordHex;
  }
  const independent = interleavedTrace(lag);
  if (JSON.stringify(independent) !== JSON.stringify(counts)) {
    throw new Error("Temporal layouts disagreed for lag " + lag);
  }
  return {
    lag,
    firstImpossibleWidth: counts.length + 1,
    widestSurvivingWordHex: witness,
    totalWords: counts.reduce((a, b) => a + b, 0),
    maximumLayer: Math.max(...counts),
    exactWordCountsByWidth: counts
  };
}

if (typeof module !== "undefined") {
  module.exports = {run, interleavedTrace};
  if (require.main === module) {
    const lastRank = process.argv[2] === undefined ? 16 : Number(process.argv[2]);
    if (!Number.isSafeInteger(lastRank) || lastRank < 0 || lastRank > 16) {
      throw new Error("Supply an integer maximum dyadic rank from 0 to 16.");
    }
    for (let rank = 0; rank <= lastRank; rank++) {
      console.log(JSON.stringify(run(rank)));
    }
  }
}
