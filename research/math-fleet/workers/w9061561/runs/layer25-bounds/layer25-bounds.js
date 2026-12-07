// Exact bounds for the 25-digit triangular inputs of OEIS A087597.
// Run: node layer25-bounds.js
// All inputs in the low-output band have their first five digits equal.
// There are nine possible prefixes, each defining one closed interval.
// Prefix search also determines the absolute minimum and maximum D(T(n))
// over the entire layer, without assuming the output itself is triangular.

"use strict";

function check(condition, message) {
  if (!condition) throw new Error(message);
}

function isqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (x + n / x) / 2n;
    if (next >= x) return x;
    x = next;
  }
}

function triangle(n) {
  return n * (n + 1n) / 2n;
}

function lastIndexAtMost(m) {
  return (isqrt(8n * m + 1n) - 1n) / 2n;
}

function digitDifference(m) {
  const input = m.toString();
  let output = "";
  for (let i = 1; i < input.length; i++) {
    output += Math.abs(input.charCodeAt(i) - input.charCodeAt(i - 1));
  }
  return BigInt(output || "0");
}

function indexInterval(prefix, freeDigits) {
  const width = 10n ** BigInt(freeDigits);
  const first = lastIndexAtMost(prefix * width - 1n) + 1n;
  const last = lastIndexAtMost((prefix + 1n) * width - 1n);
  return [first, last];
}

function extremum(largest) {
  const length = 25;
  let prefixes = Array.from({ length: 9 }, (_, i) => BigInt(i + 1));
  let output = 0n;
  for (let width = 1; width < length; width++) {
    let found = false;
    for (let rank = 0; rank < 10; rank++) {
      const difference = largest ? 9 - rank : rank;
      const extensions = [];
      for (const prefix of prefixes) {
        const last = Number(prefix % 10n);
        const choices = difference === 0 ? [last] : [last - difference, last + difference];
        for (const digit of choices) {
          if (digit < 0 || digit > 9) continue;
          const extended = 10n * prefix + BigInt(digit);
          const [firstIndex, lastIndex] = indexInterval(extended, length - width - 1);
          if (firstIndex <= lastIndex) extensions.push(extended);
        }
      }
      if (extensions.length) {
        prefixes = extensions;
        output = 10n * output + BigInt(difference);
        found = true;
        break;
      }
    }
    check(found, "nonempty output prefix lost every triangular continuation");
  }
  const inputs = prefixes.map(m => {
    const n = lastIndexAtMost(m);
    check(triangle(n) === m && digitDifference(m) === output, "extremal witness");
    return [String(n), String(m)];
  });
  return { output: String(output), inputs };
}

const BLOCK = 100000;
const BASE = BLOCK * BLOCK;
const MODULUS = 1261260;

// Split r into two base-10^5 limbs and compare its square with high * 10^10 + low.
// Every intermediate is an integer below 2^53 throughout the supported band.
function compareSquare(r, high, low) {
  const a = Math.floor(r / BLOCK);
  const b = r % BLOCK;
  const cross = 2 * a * b;
  const bottom = b * b + (cross % BLOCK) * BLOCK;
  const top = a * a + Math.floor(cross / BLOCK) + Math.floor(bottom / BASE);
  return top === high ? bottom % BASE - low : top - high;
}

function makeTables() {
  const internal = new Uint32Array(BLOCK);
  const firstDigit = new Uint8Array(BLOCK);
  for (let word = 0; word < BLOCK; word++) {
    let remaining = word;
    let right = remaining % 10;
    let place = 1;
    for (let i = 0; i < 4; i++) {
      remaining = Math.floor(remaining / 10);
      const left = remaining % 10;
      internal[word] += Math.abs(left - right) * place;
      place *= 10;
      right = left;
    }
    firstDigit[word] = right;
  }
  const squares = new Uint8Array(MODULUS);
  for (let r = 0; r < MODULUS; r++) squares[r * r % MODULUS] = 1;
  return { internal, firstDigit, squares };
}

function scanBand(suffixDigits, tables) {
  check(suffixDigits >= 1 && suffixDigits <= 20, "unsupported suffix width");
  const { internal, firstDigit, squares } = tables;
  const prefixUnit = (10n ** BigInt(25 - suffixDigits) - 1n) / 9n;
  const baseResidue = BASE % MODULUS;
  const rows = [];
  const hits = [];
  let candidates = 0;
  let exactSquareTests = 0;
  for (let leading = 1; leading <= 9; leading++) {
    const [start, stop] = indexInterval(BigInt(leading) * prefixUnit, suffixDigits);
    const first = Number(start);
    const last = Number(stop);
    const initial = triangle(start);
    let low = Number(initial % BigInt(BASE));
    let high = Number(initial / BigInt(BASE) % BigInt(BASE));
    let tests = 0;
    for (let n = first; n <= last; n++) {
      const w1 = Math.floor(high / BLOCK);
      const w2 = high % BLOCK;
      const w3 = Math.floor(low / BLOCK);
      const w4 = low % BLOCK;
      const d1 = 10000 * Math.abs(leading - firstDigit[w1]) + internal[w1];
      const d2 = 10000 * Math.abs(w1 % 10 - firstDigit[w2]) + internal[w2];
      const d3 = 10000 * Math.abs(w2 % 10 - firstDigit[w3]) + internal[w3];
      const d4 = 10000 * Math.abs(w3 % 10 - firstDigit[w4]) + internal[w4];
      const upperDifferences = d1 * BLOCK + d2;
      const lowerDifferences = d3 * BLOCK + d4;
      const fromLow = 8 * lowerDifferences + 1;
      const zHigh = 8 * upperDifferences + Math.floor(fromLow / BASE);
      const zLow = fromLow % BASE;
      if (squares[(zHigh % MODULUS * baseResidue + zLow) % MODULUS]) {
        tests++;
        let root = Math.floor(Math.sqrt(zHigh * BASE + zLow));
        // The floating approximation only seeds the exact bracket.
        while (compareSquare(root, zHigh, zLow) > 0) root--;
        while (compareSquare(root + 1, zHigh, zLow) <= 0) root++;
        if (compareSquare(root, zHigh, zLow) === 0) {
          const m = triangle(BigInt(n));
          const d = digitDifference(m);
          check(d === BigInt(upperDifferences) * BigInt(BASE) + BigInt(lowerDifferences), "word");
          check(BigInt(root) ** 2n === 8n * d + 1n, "square");
          hits.push([String(n), String(m), String((BigInt(root) - 1n) / 2n), String(d)]);
        }
      }
      // T(n+1) = T(n) + n+1. Only the last twenty digits are needed.
      const next = low + n + 1;
      low = next % BASE;
      high = (high + Math.floor(next / BASE)) % BASE;
    }
    const size = Math.max(0, last - first + 1);
    rows.push({ digit: leading, first, last, size, exactSquareTests: tests });
    candidates += size;
    exactSquareTests += tests;
  }
  return { suffixDigits, candidates, exactSquareTests, hits, rows };
}

const tables = makeTables();
const prior = 831777551199378280428828n;
check(triangle(1289788782087n) === prior, "24-digit input control");
check(digitDifference(prior) === triangle(324346124011n), "24-digit output control");
for (let i = 0; i < 20000; i++) {
  const root = BigInt(i) * 1414059n;
  for (const step of [-1n, 0n, 1n, 10000000001n]) {
    const value = root * root + step;
    if (value < 0n) continue;
    const sign = Math.sign(compareSquare(Number(root), Number(value / BigInt(BASE)), Number(value % BigInt(BASE))));
    check(sign === (step < 0n ? 1 : step > 0n ? -1 : 0), "square boundary");
  }
}
const report = { minimum: extremum(false), maximum: extremum(true), band: scanBand(20, tables) };
console.log(JSON.stringify(report, null, 2));
