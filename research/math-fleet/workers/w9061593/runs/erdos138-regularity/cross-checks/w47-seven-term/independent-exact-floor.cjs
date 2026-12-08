// Independent verification of the finite reduction in W47 a5822f57017d5826759fc1271bbca8ac7e430111.
// Every quadratic-field grid rounding below is exact; no approximation to sqrt(5) is stored.
"use strict";

function floorSqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x + n / x) / 2n;
    if (y >= x) return x;
    x = y;
  }
}

function powerTable() {
  // Each pair (L,F) represents phi^j as (L+F sqrt(5))/2, also for negative j.
  const powers = new Map([[0, [2n, 0n]], [1, [1n, 1n]]]);
  for (let i = 2; i <= 260; i++) {
    const [a, b] = powers.get(i - 1), [c, d] = powers.get(i - 2);
    powers.set(i, [a + c, b + d]);
  }
  for (let i = -1; i >= -38; i--) {
    const [a, b] = powers.get(i + 2), [c, d] = powers.get(i + 1);
    powers.set(i, [a - c, b - d]);
  }
  return powers;
}

function lowerBound(sorted, value) {
  let lo = 0, hi = sorted.length;
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (sorted[mid] < value) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

function largePhase(phase) {
  const Q = 10000n, powers = powerTable(), signedRoots = new Map(), centers = new Set();
  function floorSqrtTerm(b) {
    if (signedRoots.has(b)) return signedRoots.get(b);
    const n = 5n * (Q * b) ** 2n, r = floorSqrt(n);
    const result = b >= 0n ? r : -(r * r === n ? r : r + 1n);
    signedRoots.set(b, result);
    return result;
  }
  const ordinary = [null, ...powers.keys()];
  const squares = [null, ...[...powers.keys()].filter(b => (phase + b) % 2 === 0)];
  for (const a of ordinary) {
    for (const b of squares) {
      if (a !== null && b !== null && (a + phase) % 3 === 0 && (b + phase) % 6 === 0) continue;
      const x = a === null ? [0n, 0n] : powers.get(a);
      const y = b === null ? [0n, 0n] : powers.get(b);
      const A = 5n * x[1] + y[0], B = x[0] + y[1];
      // The represented real number is nonnegative, so the integer numerator is nonnegative.
      const numerator = Q * A + floorSqrtTerm(B);
      if (numerator < 0n) throw Error("negative grid representative");
      centers.add(numerator / 2n);
    }
  }
  const sorted = [...centers].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
  let pairs = 0;
  const survivors = Array(5).fill(0);
  for (const x of sorted) {
    // ξ=5d/phi^n in [5,5phi); 6Qξ < 485411. For each g−Qtrue in (−2,1),
    // endpoint errors differ by <3 and inner interpolation errors are <3.
    const start = lowerBound(sorted, x + 299997n), end = lowerBound(sorted, x + 485415n);
    for (let j = start; j < end; j++) {
      const y = sorted[j];
      pairs++;
      for (let i = 1; i < 6; i++) {
        const target = (6n - BigInt(i)) * x + BigInt(i) * y;
        const k = lowerBound(sorted, (target - 18n + 5n) / 6n);
        if (k === sorted.length || 6n * sorted[k] > target + 18n) break;
        survivors[i - 1]++;
      }
    }
  }
  return {phase, unique: centers.size, pairs, survivors};
}

function small() {
  const fib = [0n, 1n], shifts = new Set();
  for (let i = 2; i <= 90; i++) fib.push(fib[i - 1] + fib[i - 2]);
  for (let s = 2; s <= 90; s++) {
    for (let t = 2; t <= 45; t++) {
      if (s % 3 || t % 3) shifts.add(fib[s] + fib[t] * fib[t]);
    }
  }
  const sorted = [...shifts].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
  let neighboring = 0, firstLast = 0;
  const survivors = Array(5).fill(0);
  for (let i = 0; i < sorted.length; i++) {
    const x = sorted[i];
    for (let j = i + 1; j < sorted.length; j++) {
      const diff = sorted[j] - x;
      if (diff > 180000000n) break;
      if (diff <= 30000000n) neighboring++;
      if (diff % 6n) continue;
      firstLast++;
      for (let a = 1; a < 6; a++) {
        if (!shifts.has(x + BigInt(a) * (diff / 6n))) break;
        survivors[a - 1]++;
      }
    }
  }
  return {unique: shifts.size, neighboring, firstLast, survivors,
    lengthSix: [2, 3, 4, 5, 6, 7].every(i => shifts.has(BigInt(i)))};
}

function check() {
  const low = small(), phases = Array.from({length: 6}, (_, phase) => largePhase(phase));
  if (!low.lengthSix || low.survivors.at(-1) || phases.some(x => x.survivors.at(-1)))
    throw Error("unexpected arithmetic progression");
  return {source: "a5822f57017d5826759fc1271bbca8ac7e430111", small: low, large: phases,
    largeEndpointPairs: phases.reduce((sum, p) => sum + p.pairs, 0)};
}
if (require.main === module) console.log(JSON.stringify(check(), null, 2));
module.exports = {floorSqrt, powerTable, lowerBound};
