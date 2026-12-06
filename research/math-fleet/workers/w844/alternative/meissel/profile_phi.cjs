"use strict";

/** Evaluate the cube-root Legendre sieve using a bounded prime-rank table. */
function makeEvaluator(limit, smallLimit = 8192, smallRanks = 64) {
  const composite = new Uint8Array(limit + 1);
  for (let p = 2; p * p <= limit; p++) {
    if (!composite[p]) for (let j = p * p; j <= limit; j += p) composite[j] = 1;
  }
  const primes = [];
  const count = new Uint32Array(limit + 1);
  for (let n = 1; n <= limit; n++) {
    if (n > 1 && !composite[n]) primes.push(n);
    count[n] = primes.length;
  }
  const small = [Uint32Array.from({length: smallLimit + 1}, (_, n) => n)];
  for (let a = 1; a <= smallRanks; a++) {
    const previous = small[a - 1], p = primes[a - 1], row = new Uint32Array(smallLimit + 1);
    for (let n = 0; n <= smallLimit; n++) row[n] = previous[n] - previous[Math.floor(n / p)];
    small.push(row);
  }
  const period = 30030;
  const wheel = new Uint32Array(period + 1);
  for (let t = 1; t <= period; t++) {
    wheel[t] = wheel[t - 1] + (primes.slice(0, 6).every(p => t % p !== 0) ? 1 : 0);
  }
  if (wheel[period] !== 5760) throw Error("Incorrect six-prime period");
  const stats = {visits: 0, small: 0, square: 0, wheel: 0, trivial: 0};
  function phi(n, a) {
    if (!Number.isSafeInteger(n) || n < 0 || a < 0 || a > primes.length) throw Error("Invalid sieve node");
    let subtracted = 0;
    while (true) {
      stats.visits++;
      if (a <= smallRanks && n <= smallLimit) { stats.small++; return small[a][n] - subtracted; }
      if (a === 0) return n - subtracted;
      const p = primes[a - 1];
      if (n < p) { stats.trivial++; return (n === 0 ? 0 : 1) - subtracted; }
      if (n <= limit && n < (p + 1) * (p + 1)) {
        stats.square++;
        return 1 + count[n] - a - subtracted;
      }
      if (a === 6) {
        stats.wheel++;
        return Math.floor(n / period) * 5760 + wheel[n % period] - subtracted;
      }
      subtracted += phi(Math.floor(n / p), a - 1);
      a--;
    }
  }
  return {primes, count, phi, stats, limit, smallLimit, smallRanks};
}

function profile(target, options = {}) {
  const engine = makeEvaluator(target.z, options.smallLimit, options.smallRanks);
  const rank = engine.count[target.y];
  if (rank !== target.a || engine.count[target.z] !== target.b) throw Error("Incorrect prime ranks");
  const start = options.startRank ?? 1, end = options.endRank ?? rank;
  let total = 0;
  const blocks = [];
  for (let a = start; a <= end; a++) {
    const p = engine.primes[a - 1];
    const before = engine.stats.visits;
    const cut = engine.phi(Math.floor(target.x / p), a - 1);
    if (!Number.isSafeInteger(cut) || cut < 0) throw Error("Invalid sieve difference");
    total += cut;
    blocks.push({a, p, cut, visits: engine.stats.visits - before});
  }
  return {target, start, end, subtracted: total, complete: start === 1 && end === rank,
    rough: start === 1 && end === rank ? target.x - total : null, blocks, stats: engine.stats};
}

module.exports = {makeEvaluator, profile};
if (require.main === module) {
  const fs = require("node:fs");
  const [input, targetText, startText, endText, output] = process.argv.slice(2);
  const targets = JSON.parse(fs.readFileSync(input, "utf8"));
  const result = profile(targets[Number(targetText)], {startRank: Number(startText), endRank: Number(endText)});
  fs.writeFileSync(output, JSON.stringify(result, null, 2) + "\n");
}
