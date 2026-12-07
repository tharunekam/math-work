"use strict";

const fs = require("node:fs");

function primeDivisors(value) {
  const divisors = [];
  for (let p = 2; p * p <= value; p++) {
    if (value % p) continue;
    divisors.push(p);
    while (value % p === 0) value /= p;
  }
  if (value > 1) divisors.push(value);
  return divisors;
}

function projectedMaxima(support, mode, prime) {
  const D = support.reduce((product, value) => product * value, 1);
  const period = 2 * mode * D;
  if (primeDivisors(prime)[0] !== prime) throw Error("Expected a prime modulus");
  if (!Number.isSafeInteger((prime - 1) ** 2)) throw Error("Squared residue exceeds exact integer arithmetic");

  const fib = new Uint32Array(6 * D + 2);
  fib[1] = 1;
  for (let i = 2; i < fib.length; i++) fib[i] = (fib[i - 1] + fib[i - 2]) % prime;
  const isPeriod = n => fib[n] === 0 && fib[n + 1] === 1;
  const factors = primeDivisors(period);
  if (!isPeriod(period) || factors.some(p => isPeriod(period / p))) throw Error("Incorrect period");

  const sides = [2, 4].map(b => Array.from({length: D}, (_, i) => fib[6 * i + b]));
  const left = new Uint32Array(prime);
  const right = new Uint32Array(prime);
  const lastGroup = new Uint32Array(prime);
  let group = 0;
  const phases = [];
  for (let phase = 0; phase < 6; phase++) {
    const squares = Array.from({length: D}, (_, i) => fib[6 * i + phase] ** 2 % prime);
    const phaseMaxima = [];
    for (let mask = 1; mask < 8; mask++) {
      const complement = support.reduce((v, p, i) => mask & (1 << i) ? v : v * p, 1);
      let bestLeft = 0, bestRight = 0, bestTotal = 0;
      for (let start = 0; start < complement; start++) {
        group++;
        for (let t = start; t < D; t += complement) {
          for (let side = 0; side < 2; side++) {
            for (const x of sides[side]) {
              let residue = x + squares[t];
              if (residue >= prime) residue -= prime;
              if (lastGroup[residue] !== group) {
                lastGroup[residue] = group;
                left[residue] = right[residue] = 0;
              }
              if (side === 0) bestLeft = Math.max(bestLeft, ++left[residue]);
              else bestRight = Math.max(bestRight, ++right[residue]);
              bestTotal = Math.max(bestTotal, left[residue] + right[residue]);
            }
          }
        }
      }
      phaseMaxima.push([mask, bestLeft, bestRight, bestTotal]);
    }
    phases.push(phaseMaxima);
  }
  return {support, mode, prime, D, exact_period: period, period_prime_divisors: factors,
          phases, ordered_cells_per_phase: 2 * D * D};
}

if (require.main === module) {
  if (process.argv.length === 2) {
    process.stdout.write(JSON.stringify(projectedMaxima([7, 13, 17], 3, 185641), null, 2) + "\n");
  } else {
    for (const path of process.argv.slice(2)) {
      const stored = JSON.parse(fs.readFileSync(path, "utf8"));
      for (const row of Array.isArray(stored) ? stored : [stored]) {
        const actual = projectedMaxima(row.support, row.mode, row.prime);
        if (JSON.stringify(actual) !== JSON.stringify(row)) throw Error("Projection mismatch in " + path);
        process.stdout.write("Verified " + row.prime + "\n");
      }
    }
  }
}
