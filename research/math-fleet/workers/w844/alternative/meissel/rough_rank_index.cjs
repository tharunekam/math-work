"use strict";

// A rank dictionary over the smallest prime factor of the integers 1,...,limit.
// The final label represents 1 and the primes larger than sqrt(limit).
function pop32(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  x = (x + (x >>> 4)) & 0x0f0f0f0f;
  return (Math.imul(x, 0x01010101) >>> 24);
}

function makeRoughIndex(limit) {
  const composite = new Uint8Array(limit + 1);
  const primes = [], pi = new Uint32Array(limit + 1);
  for (let p = 2; p * p <= limit; p++) {
    if (!composite[p]) for (let k = p * p; k <= limit; k += p) composite[k] = 1;
  }
  for (let k = 1; k <= limit; k++) {
    if (k > 1 && !composite[k]) primes.push(k);
    pi[k] = primes.length;
  }
  const ranks = pi[Math.floor(Math.sqrt(limit))], sentinel = ranks + 1;
  let values = new Uint16Array(limit), scratch = new Uint16Array(limit);
  values.fill(sentinel);
  // Descending assignment leaves exactly the smallest prime divisor in a cell.
  for (let a = ranks; a > 0; a--) {
    const p = primes[a - 1];
    for (let k = p; k <= limit; k += p) values[k - 1] = a;
  }
  const levels = [];
  for (let bit = Math.floor(Math.log2(sentinel)); bit >= 0; bit--) {
    const words = new Uint32Array(Math.ceil(limit / 32));
    let zeroes = 0;
    for (let j = 0; j < limit; j++) {
      if ((values[j] >>> bit) & 1) words[j >>> 5] |= 1 << (j & 31);
      else zeroes++;
    }
    const before = new Uint32Array(words.length + 1);
    for (let j = 0; j < words.length; j++) before[j + 1] = before[j] + pop32(words[j]);
    let i0 = 0, i1 = zeroes;
    for (const value of values) {
      if ((value >>> bit) & 1) scratch[i1++] = value;
      else scratch[i0++] = value;
    }
    if (i0 !== zeroes || i1 !== limit) throw Error("invalid stable partition");
    levels.push({words, before, zeroes, bit});
    [values, scratch] = [scratch, values];
  }
  function onePrefix(level, stop) {
    const word = stop >>> 5, rem = stop & 31;
    return level.before[word] + (rem === 0 ? 0 : pop32(level.words[word] & (2 ** rem - 1)));
  }
  function rough(n, a) {
    if (n === 0 || a === 0) return n;
    if (a > ranks) return 1 + pi[n] - Math.min(a, pi[n]);
    const threshold = a + 1;
    let lo = 0, hi = n, excluded = 0;
    for (const level of levels) {
      const left = onePrefix(level, lo), right = onePrefix(level, hi);
      if ((threshold >>> level.bit) & 1) {
        excluded += (hi - right) - (lo - left);
        lo = level.zeroes + left;
        hi = level.zeroes + right;
      } else {
        lo -= left;
        hi -= right;
      }
    }
    return n - excluded;
  }
  return {limit, ranks, primes, pi, rough,
    rankBytes: levels.reduce((x, l) => x + l.words.byteLength + l.before.byteLength, 0),
    levels: levels.length};
}

function compute(target) {
  const started = Date.now(), index = makeRoughIndex(target.z);
  const buildMs = Date.now() - started, wheel = new Uint32Array(30031);
  for (let n = 1; n <= 30030; n++) {
    wheel[n] = wheel[n - 1] + (index.primes.slice(0, 6).every(p => n % p !== 0) ? 1 : 0);
  }
  if (wheel[30030] !== 5760 || index.pi[target.y] !== target.a || index.pi[target.z] !== target.b) {
    throw Error("reference ranks disagree");
  }
  const visits = {total: 0, bounded: 0, square: 0, wheel: 0, rankZero: 0};
  function phi(n, a) {
    let sum = 0;
    for (;;) {
      visits.total++;
      if (n <= index.limit) {
        if (a > index.ranks) visits.square++; else visits.bounded++;
        return index.rough(n, a) - sum;
      }
      if (a === 0) { visits.rankZero++; return n - sum; }
      if (a === 6) {
        visits.wheel++;
        return Math.floor(n / 30030) * 5760 + wheel[n % 30030] - sum;
      }
      const p = index.primes[a - 1];
      sum += phi(Math.floor(n / p), a - 1);
      a--;
    }
  }
  const cuts = [];
  let remaining = target.x;
  for (let a = 1; a <= target.a; a++) {
    const p = index.primes[a - 1];
    const cut = phi(Math.floor(target.x / p), a - 1);
    if (!Number.isSafeInteger(cut) || cut < 0 || cut > remaining) throw Error("invalid cut at " + a);
    remaining -= cut;
    cuts.push(cut);
  }
  return {rough: remaining, primeCounting: remaining + target.a - 1 - target.semiprimes,
    cuts, visits, buildMs, totalMs: Date.now() - started,
    index: {limit: index.limit, smallPrimeRanks: index.ranks, levels: index.levels,
            packedRankBytes: index.rankBytes}};
}

function controls() {
  const limit = 315, index = makeRoughIndex(limit), expected = Array(limit + 1).fill(1);
  expected[0] = 0;
  let count = 0;
  for (let a = 0; a <= index.primes.length; a++) {
    if (a > 0) for (let k = index.primes[a - 1]; k <= limit; k += index.primes[a - 1]) expected[k] = 0;
    let total = 0;
    for (let k = 0; k <= limit; k++) {
      total += expected[k];
      if (index.rough(k, a) !== total) throw Error("sieve rank mismatch: " + k + "/" + a);
      count++;
    }
  }
  return count;
}

module.exports = {makeRoughIndex, compute, controls};
if (require.main === module) {
  const fs = require("node:fs");
  const [targetFile, cutDir] = process.argv.slice(2);
  const targets = JSON.parse(fs.readFileSync(targetFile, "utf8")).results;
  const pilot = controls();
  for (const t of targets) {
    const result = compute(t);
    const expected = fs.readFileSync(cutDir + "/rank-cuts-" + t.x + ".jsonl", "utf8").trim().split("\n").map(line => JSON.parse(line).cut);
    if (result.cuts.length !== expected.length || !expected.every((n, j) => n === result.cuts[j])) throw Error("rank cuts differ");
    delete result.cuts;
    console.log(JSON.stringify({controls: pilot, x: t.x, ...result}));
  }
}
