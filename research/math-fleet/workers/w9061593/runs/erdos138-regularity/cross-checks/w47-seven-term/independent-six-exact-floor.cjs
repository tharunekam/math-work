// Reuse the elementary exact-field and binary-search operations from the separate seven-term test.
"use strict";
const {floorSqrt, powerTable, lowerBound} = require("./independent-exact-floor.cjs");

function large(phase) {
  const Q = 100000n, powers = powerTable(), cachedRoots = new Map(), labels = new Map();
  const ordinary = [null, ...powers.keys()];
  const squares = [null, ...[...powers.keys()].filter(b => (phase + b) % 2 === 0)];
  for (const a of ordinary) {
    for (const b of squares) {
      if (a !== null && b !== null && (a + phase) % 3 === 0 && (b + phase) % 6 === 0) continue;
      const x = a === null ? [0n, 0n] : powers.get(a);
      const y = b === null ? [0n, 0n] : powers.get(b);
      const A = 5n * x[1] + y[0], B = x[0] + y[1];
      if (!cachedRoots.has(B)) {
        const n = 5n * (Q * B) ** 2n, r = floorSqrt(n);
        cachedRoots.set(B, B >= 0n ? r : -(r * r === n ? r : r + 1n));
      }
      const numerator = Q * A + cachedRoots.get(B);
      if (numerator < 0n) throw Error("negative center");
      const g = numerator / 2n;
      if (!labels.has(g)) labels.set(g, []);
      labels.get(g).push([a, b]);
    }
  }
  const sorted = [...labels.keys()].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
  const witnesses = [];
  let pairs = 0;
  function window(x, y, i) {
    const target = (5n - BigInt(i)) * x + BigInt(i) * y;
    // Every rounded scaled row differs from the true row by an amount in (−1.1,0.1).
    // Interpolation of the two endpoints consequently incurs less than 1.2.
    return [lowerBound(sorted, (target - 10n + 4n) / 5n),
            lowerBound(sorted, (target + 10n) / 5n + 1n)];
  }
  for (const x of sorted) {
    const first = lowerBound(sorted, x + 2499998n), stop = lowerBound(sorted, x + 4045088n);
    for (let j = first; j < stop; j++) {
      const y = sorted[j];
      pairs++;
      const rows = [[...labels.get(x)]];
      for (let i = 1; i < 5; i++) {
        const [lo, hi] = window(x, y, i);
        if (lo >= hi) break;
        rows.push(sorted.slice(lo, hi).flatMap(k => labels.get(k)));
      }
      if (rows.length === 5) {
        rows.push([...labels.get(y)]);
        witnesses.push({first: String(x), last: String(y), rows});
      }
    }
  }
  return {phase, centers: sorted.length, pairs, witnesses};
}

function small() {
  const bound = 30000000n, fib = [0n, 1n], shifts = new Set();
  for (let i = 2; i <= 90; i++) fib.push(fib[i - 1] + fib[i - 2]);
  for (let s = 2; s <= 90; s++) {
    for (let t = 2; t <= 45; t++) {
      if (s % 3 || t % 3) shifts.add(fib[s] + fib[t] * fib[t]);
    }
  }
  const sorted = [...shifts].sort((a, b) => a < b ? -1 : a > b ? 1 : 0), hits = [];
  let endpointPairs = 0;
  for (let i = 0; i < sorted.length; i++) {
    const x = sorted[i];
    for (let j = i + 1; j < sorted.length; j++) {
      const diameter = sorted[j] - x;
      if (diameter > 5n * bound) break;
      if (diameter % 5n) continue;
      endpointPairs++;
      const d = diameter / 5n;
      if ([1n, 2n, 3n, 4n].every(k => shifts.has(x + k * d))) hits.push([String(x), String(d)]);
    }
  }
  const predicted = [["2", "1"], ["2", "5"], ["6", "8"]];
  for (let n = 5; fib[n + 2] <= bound; n++) {
    if (![0, 4, 5].includes(n % 6)) continue;
    const x = n % 2 ? fib[n - 1] + fib[(n - 1) / 2] ** 2n :
      fib[n + 1] + fib[(n - 2) / 2] ** 2n;
    predicted.push([String(x), String(fib[n + 2])]);
  }
  if (JSON.stringify(hits.slice().sort()) !== JSON.stringify(predicted.sort()))
    throw Error("classified and observed six-term pairs differ");
  return {endpointPairs, hits, initialExceptions: [["2", "1"], ["2", "5"], ["6", "8"]]};
}

function check() {
  if (1000000n * (6n * 5n ** 35n * 8n ** 4n + 4n * 5n ** 39n) >= 8n ** 39n)
    throw Error("discarded terms may exceed one tenth of a grid unit");
  const phases = Array.from({length: 6}, (_, p) => large(p));
  if (phases.map(p => p.witnesses.length).join() !== "1,0,0,0,1,1") throw Error("phase census");
  return {small: small(), large: phases};
}
console.log(JSON.stringify(check(), null, 2));
