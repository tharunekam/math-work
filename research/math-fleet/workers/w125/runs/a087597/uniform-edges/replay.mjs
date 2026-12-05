"use strict";

// Validate the residue table, reduced denominators, and all constant-step
// closed decimal walks of widths up to 12 with independent integer arithmetic.
function requireFact(condition, context) {
  if (!condition) throw new Error(context);
}

function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function denominator(numerator, denominator) {
  return denominator / gcd(numerator, denominator);
}

function mod(value, modulus) {
  return ((value % modulus) + modulus) % modulus;
}

function elevenValuation(x) {
  let exponent = 0;
  while (x % 11n === 0n) {
    exponent++;
    x /= 11n;
  }
  return exponent;
}

function littleEndian(digits) {
  return digits.reduceRight((n, d) => 10n * n + BigInt(d), 0n);
}

let rationals = 0;
for (let b = 1n; b <= 80n; b++) {
  for (let a = 1n; a <= 96n; a++) {
    if (gcd(a, b) !== 1n) continue;
    for (let j = 0n; j < 7n; j++) {
      const n = b * j - a;
      requireFact(denominator(a * a, b * b) === b * b, "square endpoint");
      requireFact(denominator(n * (n + b), b * b) === b * b, "adjacent endpoint");
      rationals++;
    }
  }
}

const survivors = [];
let residueRows = 0;
for (let r = 0; r < 9; r++) {
  if (r % 3 === 0) continue;
  for (let j = 0; j < 3; j++) {
    const upper = mod(5 * r * r, 9);
    const lower = mod(-5 * (3 * j - r) * (3 * j + 3 - r), 9);
    requireFact(upper % 3 === 2 && lower % 3 === 1, "orientation");
    if (upper < 5 && lower < 5) survivors.push([lower, upper, r, j]);
    residueRows++;
  }
}
survivors.sort((a,b) => a[0]-b[0] || a[2]-b[2]);
const expected = [[1,2,2,0],[1,2,7,2],[4,2,2,2],[4,2,7,0]];
requireFact(JSON.stringify(survivors) === JSON.stringify(expected), "modulo nine table");

const counts = Array.from({length: 13}, () => Array(10).fill(0));
for (let width = 1; width <= 12; width++) {
  const q = 10n ** BigInt(width) - 1n;
  for (let jump = 0; jump <= 9; jump++) {
    function visit(word) {
      const last = word[word.length-1];
      if (word.length === width) {
        if (Math.abs(last-word[0]) !== jump) return;
        const edges = word.map((d,i) => Math.abs(d-word[(i+1)%width]));
        requireFact(9n*littleEndian(edges) === BigInt(jump)*q, "cyclic edge census");
        requireFact(jump === 0 || width % 2 === 0, "closed walk parity");
        const alphabet = [...new Set(word)].sort((a,b) => a-b);
        if (jump >= 5 || (jump > 0 && alphabet.length === 2)) {
          requireFact(alphabet.length === 2, "two alternating digits");
          requireFact(elevenValuation(denominator(littleEndian(word),q)) === 1,
                      "alternating input denominator");
        }
        if (jump === 4 && alphabet.length > 2) {
          const digits = alphabet.join(",");
          requireFact(digits === "0,4,8" || digits === "1,5,9", "three digit path");
        }
        counts[width][jump]++;
        return;
      }
      for (const next of new Set([last-jump, last+jump])) {
        if (0 <= next && next <= 9) visit([...word, next]);
      }
    }
    for (let start = 0; start <= 9; start++) visit([start]);
  }
}
const totalWalks = counts.flat().reduce((sum,n) => sum+n, 0);
console.log(JSON.stringify({
  rationalEndpointCases: rationals,
  residueRows,
  survivingRowsLowerUpperSlopeSeed: survivors,
  pointedClosedWords: totalWalks,
  closedWordsByWidth: counts.slice(1).map(row => row.reduce((a,b) => a+b,0)),
  maximumWidth: 12
}, null, 2));
