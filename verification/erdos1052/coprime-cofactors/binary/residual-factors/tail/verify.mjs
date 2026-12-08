// Run with Node.js: node verify.mjs
// Every bound is an integer number of units of 10^(-80), rounded upward.
const scale = 10n ** 80n;
const cutoff = 10n ** 50n;
const bases = [2n, 3n, 5n, 7n, 11n];
const targets = [
  { threshold: 10n ** 12n, limit: 2837794031n * 10n ** 60n },
  { threshold: 10n ** 15n, limit: 3823995378n * 10n ** 57n },
];

function roundUp(numerator, denominator) {
  return (numerator + denominator - 1n) / denominator;
}

function powerMod(base, exponent, modulus) {
  let value = 1n;
  let factor = base % modulus;
  while (exponent > 0n) {
    if (exponent % 2n === 1n) value = value * factor % modulus;
    factor = factor * factor % modulus;
    exponent /= 2n;
  }
  return value;
}

const survivors = [13n];
let parityCompatible = 0;
let rows = 0;
for (let power53 = 1n; 2n * power53 <= cutoff; power53 *= 53n) {
  const b = rows++;
  for (let a = 1, w = 2n * power53; w <= cutoff; ++a, w *= 2n) {
    const t = w - 1n;
    if ((a + b) % 2 !== 1 || t <= 64n) continue;
    ++parityCompatible;
    if (bases.every(base => powerMod(base, t - 1n, t) === 1n)) survivors.push(t);
  }
}
survivors.sort((left, right) => left < right ? -1 : left > right ? 1 : 0);

const remainder = roundUp(2n * BigInt(rows + 2) * scale, cutoff - 2n);
const results = targets.map(({threshold, limit}) => {
  const small = survivors.filter(t => t <= threshold);
  const large = survivors.filter(t => t > threshold);
  const terminalMass = large.reduce((sum, t) => sum + roundUp(scale, t - 1n), 0n);
  const bound = roundUp(2n * BigInt(small.length) * scale, threshold)
    + 2n * (terminalMass + remainder);
  if (bound >= limit) throw new Error("The claimed strict upper bound failed.");
  return {
    threshold: threshold.toString(),
    small_terminal_candidates: small.map(String),
    large_terminal_candidates_through_cutoff: large.length,
    large_terminal_reciprocal_upper_units: terminalMass.toString(),
    reciprocal_tail_upper_units: bound.toString(),
    claimed_strict_limit_units: limit.toString(),
  };
});

console.log(JSON.stringify({
  scale: scale.toString(),
  weight_cutoff: cutoff.toString(),
  fermat_bases: bases.map(Number),
  exponent_rows: rows,
  parity_compatible_weights_with_t_above_64: parityCompatible,
  unsearched_terminal_reciprocal_upper_units: remainder.toString(),
  results,
}, null, 2));
