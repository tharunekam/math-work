/* Validate both sides of Y(73) directly on positive integers 1 through 190. */
import { readFileSync } from "node:fs";

function verify(witnesses, start) {
  const primes = [];
  for (let prime = 2; prime <= 73; prime++) {
    if (primes.every(divisor => prime % divisor !== 0)) primes.push(prime);
  }
  const small = [3, 5, 7, 11];
  const certificates = new Map();
  for (const [residues, weights] of witnesses) {
    const key = residues.join(",");
    if (![3, 4].includes(residues.length) || certificates.has(key)) {
      throw new Error("Invalid branch length or repeated branch " + key);
    }
    if (residues.some((r, i) => !Number.isInteger(r) || r < 0 || r >= small[i])) {
      throw new Error("Invalid residue in " + key);
    }
    if (weights.some(w => !Number.isSafeInteger(w) || w < 0)) {
      throw new Error("Invalid integer weight in " + key);
    }
    certificates.set(key, weights);
  }

  const used = new Set();
  const histogram = {};
  let checked = 0;
  for (let survivingParity = 0; survivingParity < 2; survivingParity++) {
    // The half-indices 1..95 are sent to the even or odd surviving integers.
    const shift = survivingParity === 0 ? 0 : -1;
    for (let r3 = 0; r3 < 3; r3++) {
      for (let r5 = 0; r5 < 5; r5++) {
        for (let r7 = 0; r7 < 7; r7++) {
          for (let r11 = 0; r11 < 11; r11++) {
            const residues = [r3, r5, r7, r11];
            const half = small.map((p, i) => {
              for (let r = 0; r < p; r++) {
                if ((2 * r + shift - residues[i]) % p === 0) return r;
              }
              throw new Error("Missing residue preimage");
            });
            const matches = [half.slice(0, 3).join(","), half.join(",")]
              .filter(key => certificates.has(key));
            if (matches.length !== 1) throw new Error("Branch coverage is ambiguous or incomplete");
            const key = matches[0];
            used.add(key);
            const depth = key.split(",").length;
            const weights = certificates.get(key);
            const mass = Array(191).fill(0n);
            let index = 0;
            for (let t = 1; t <= 95; t++) {
              const x = 2 * t + shift;
              if (small.slice(0, depth).every((p, i) => x % p !== residues[i])) {
                if (index >= weights.length) throw new Error("Insufficient weights at " + key);
                mass[x] = BigInt(weights[index++]);
              }
            }
            if (index !== weights.length) throw new Error("Excess weights at " + key);
            const total = mass.reduce((a, b) => a + b, 0n);
            let capacity = 0n;
            for (const p of primes) {
              const classes = Array(p).fill(0n);
              for (let x = 1; x <= 190; x++) classes[x % p] += mass[x];
              const index = small.indexOf(p);
              if (p === 2) capacity += classes[1 - survivingParity];
              else if (index >= 0) capacity += classes[residues[index]];
              else capacity += classes.reduce((a, b) => a > b ? a : b);
            }
            const slack = total - capacity;
            if (slack <= 0n) throw new Error("Capacity is too large at " + key);
            histogram[slack] = (histogram[slack] || 0) + 1;
            checked++;
          }
        }
      }
    }
  }
  if (used.size !== certificates.size || checked !== 2310) throw new Error("Incomplete census");

  const lowerResidues = primes.map(p => Number((BigInt(p) - start % BigInt(p)) % BigInt(p)));
  const assigned = Object.fromEntries(primes.map(p => [p, 0]));
  for (let x = 1; x <= 189; x++) {
    const index = primes.findIndex((p, i) => x % p === lowerResidues[i]);
    if (index < 0) throw new Error("Uncovered lower-witness integer " + x);
    assigned[primes[index]]++;
  }
  for (const x of [0, 190]) {
    if (primes.some((p, i) => x % p === lowerResidues[i])) throw new Error("Covered endpoint");
  }
  const slacks = Object.keys(histogram).map(Number);
  return {
    primes, interval_upper: 190, excluded_physical_assignments: checked,
    distinct_weight_certificates: used.size, min_slack: String(Math.min(...slacks)),
    max_slack: String(Math.max(...slacks)), slack_histogram: histogram,
    lower_interval: [1, 189], start: String(start), lower_residues: lowerResidues,
    first_covering_prime_counts: assigned, exact_finite_value: 189
  };
}

const witnesses = JSON.parse(readFileSync(new URL("./weighted-73.json", import.meta.url), "utf8"));
const result = verify(witnesses, 7749922993964328243187816621n);
console.log(JSON.stringify(result, null, 2));
