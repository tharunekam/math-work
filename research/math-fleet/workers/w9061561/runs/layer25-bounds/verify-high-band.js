// Independent check of the three-leading-nine output band for OEIS A087597.
// Run: node verify-high-band.js
"use strict";

const BASE = 100000000;
const HALF = 10000;
const MODULUS = 3 * 5 * 7 * 11 * 13 * 17 * 19;
const MODULUS_2 = 23 * 29 * 31;

function assert(test, msg) {
  if (!test) throw new Error(msg);
}

function triangle(n) {
  return n * (n + 1n) / 2n;
}

function firstAtLeast(value) {
  let low = 0n;
  let high = 1n;
  while (triangle(high) < value) high *= 2n;
  while (high - low > 1n) {
    const mid = (low + high) / 2n;
    if (triangle(mid) < value) low = mid;
    else high = mid;
  }
  return high;
}

function triangularResidues(mod) {
  const residues = new Uint8Array(mod);
  // Both moduli are odd, so the triangular sequence is periodic modulo mod.
  for (let j = 0; j < mod; j++) residues[j * (j + 1) / 2 % mod] = 1;
  return residues;
}

const firstSieve = triangularResidues(MODULUS);
const secondSieve = triangularResidues(MODULUS_2);
const heads = new Uint8Array(HALF);
const inner = new Uint16Array(HALF);
for (let word = 0; word < HALF; word++) {
  const digits = String(word).padStart(4, "0").split("").map(Number);
  heads[word] = digits[0];
  inner[word] = 100 * Math.abs(digits[0] - digits[1]) +
    10 * Math.abs(digits[1] - digits[2]) + Math.abs(digits[2] - digits[3]);
}

function differenceBlock(word, previous) {
  const left = Math.floor(word / HALF);
  const right = word % HALF;
  const firstEdge = previous === null ? 0 : Math.abs(previous - heads[left]);
  return (firstEdge * 1000 + inner[left]) * HALF +
    1000 * Math.abs(left % 10 - heads[right]) + inner[right];
}

function residue(top, middle, bottom, mod, baseMod) {
  return (((top * baseMod + middle) % mod) * baseMod + bottom) % mod;
}

function scanRange(first, last) {
  const initial = triangle(BigInt(first));
  const b = BigInt(BASE);
  const leading = Number(initial / (b * b * b));
  assert(leading === Number(triangle(BigInt(last)) / (b * b * b)) && leading < 10,
    "expected a fixed digit above three eight-digit blocks");
  const prefix = leading === 0 ? null : leading;
  let top = Number(initial / (b * b) % b);
  let middle = Number(initial / b % b);
  let bottom = Number(initial % b);
  const hits = [];
  let exactTests = 0;
  const base1 = BASE % MODULUS;
  const base2 = BASE % MODULUS_2;
  for (let n = first; n <= last; n++) {
    const a0 = differenceBlock(top, prefix);
    const a1 = differenceBlock(middle, top % 10);
    const a2 = differenceBlock(bottom, middle % 10);
    if (firstSieve[residue(a0, a1, a2, MODULUS, base1)] &&
        secondSieve[residue(a0, a1, a2, MODULUS_2, base2)]) {
      exactTests++;
      const d = (BigInt(a0) * b + BigInt(a1)) * b + BigInt(a2);
      let j = BigInt(Math.floor(Math.sqrt(2 * Number(d))));
      while (triangle(j) > d) j--;
      while (triangle(j + 1n) <= d) j++;
      if (triangle(j) === d) hits.push([String(n), String(triangle(BigInt(n))), String(j), String(d)]);
    }
    const nextBottom = bottom + n + 1;
    bottom = nextBottom % BASE;
    const nextMiddle = middle + Math.floor(nextBottom / BASE);
    middle = nextMiddle % BASE;
    top += Math.floor(nextMiddle / BASE);
  }
  return {first, last, candidates: last - first + 1, exactTests, hits};
}

const known = scanRange(1289788782080, 1289788782090);
assert(known.hits.length === 1 && known.hits[0].join(",") ===
  "1289788782087,831777551199378280428828,324346124011,52600204080641668426066",
  "independent detector failed its positive control");
const scale = 10n ** 21n;
const first = firstAtLeast(9090n * scale);
const last = firstAtLeast(9091n * scale) - 1n;
assert(first > 0n && triangle(first - 1n) < 9090n * scale && triangle(first) >= 9090n * scale &&
  triangle(last) < 9091n * scale && triangle(last + 1n) >= 9091n * scale, "interval endpoints");

// Literal decimal reconstruction and independent square-bracket comparison.
let samples = 0;
for (let q = 0n; q <= 16384n; q++) {
  const n = first + q * (last - first) / 16384n;
  const m = triangle(n);
  const text = String(m);
  let literal = 0n;
  for (let t = 1; t < text.length; t++)
    literal = 10n * literal + BigInt(Math.abs(Number(text[t]) - Number(text[t-1])));
  const base = BigInt(BASE);
  const chunks = [Number(m / (base * base) % base), Number(m / base % base), Number(m % base)];
  const ds = [differenceBlock(chunks[0], Number(m / (base ** 3n))),
    differenceBlock(chunks[1], chunks[0] % 10), differenceBlock(chunks[2], chunks[1] % 10)];
  const rebuilt = (BigInt(ds[0]) * base + BigInt(ds[1])) * base + BigInt(ds[2]);
  assert(rebuilt === literal && literal >= 999n * scale && literal < 1000n * scale,
    "sampled difference or decimal prefix mismatch");
  for (const mod of [MODULUS, MODULUS_2])
    assert(residue(ds[0], ds[1], ds[2], mod, BASE % mod) === Number(literal % BigInt(mod)),
      "sampled modular arithmetic mismatch");
  samples++;
}

console.log(JSON.stringify({samples, ...scanRange(Number(first), Number(last))}, null, 2));
