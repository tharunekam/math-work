import { primeGate } from "../../frobenian-support/prime-gate.mjs";

const limit = Number(process.argv[2] ?? 10000000);
const N = 24 * 8782;
const { bad } = primeGate(limit, N);
const scale = 10n ** 24n;
let lower = scale;
let upper = scale;
for (const prime of bad) {
  const p = BigInt(prime);
  const denominator = p * (p + 1n);
  const numerator = denominator - 1n;
  lower = lower * numerator / denominator;
  upper = (upper * numerator + denominator - 1n) / denominator;
}
const H = BigInt(limit);
console.log(JSON.stringify({
  target: 8782,
  cutoff: limit,
  badPrimes: bad.length,
  scale: scale.toString(),
  cutoffLower: lower.toString(),
  cutoffUpper: upper.toString(),
  densityLower: (lower * H / (H + 1n)).toString(),
  densityUpper: upper.toString()
}, null, 2));
