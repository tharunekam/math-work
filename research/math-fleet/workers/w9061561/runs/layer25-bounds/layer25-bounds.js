// Exact bounds for the 25-digit triangular inputs of OEIS A087597.
// Run: node layer25-bounds.js
// All inputs in the low-output band have their first five digits equal.
// There are nine possible prefixes, each defining one closed interval.
// Prefix search also determines the absolute minimum and maximum D(T(n))
// over the entire layer, without assuming the output itself is triangular.
// The high-output band D >= 999 * 10^21 forces initial digits 9090.
// Its ten five-digit prefixes split the search into adjacent closed intervals.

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

function scanInterval(start, stop, tables) {
  const { internal, firstDigit, squares } = tables;
  const baseResidue = BASE % MODULUS;
  const hits = [];
  const first = Number(start);
  const initial = triangle(start);
  const fixed = initial / BigInt(BASE) / BigInt(BASE);
  check(fixed > 0n && triangle(stop) / BigInt(BASE) / BigInt(BASE) === fixed, "fixed leading digits");
  const leading = Number(fixed % 10n);
  const topDifferences = Number(digitDifference(fixed));
  check(fixed < 100000n && Number.isSafeInteger(Number(stop)), "input exceeds 25 digits");
  const last = Number(stop);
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
    const upperDifferences = topDifferences * BASE + d1 * BLOCK + d2;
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
    // The leading digits stay fixed on this interval. Retain the last twenty.
    const next = low + n + 1;
    low = next % BASE;
    high = (high + Math.floor(next / BASE)) % BASE;
  }
  return {first, last, size: last - first + 1, exactSquareTests: tests, hits};
}

function scanPrefixes(prefixes, suffixDigits, tables) {
  const rows = [];
  const hits = [];
  let candidates = 0;
  let exactSquareTests = 0;
  for (const prefix of prefixes) {
    const [start, stop] = indexInterval(prefix, suffixDigits);
    const result = start <= stop ? scanInterval(start, stop, tables) :
      {first: Number(start), last: Number(stop), size: 0, exactSquareTests: 0, hits: []};
    const {hits: matches, ...row} = result;
    hits.push(...matches);
    rows.push({prefix: String(prefix), ...row});
    candidates += row.size;
    exactSquareTests += row.exactSquareTests;
  }
  return {suffixDigits, candidates, exactSquareTests, hits, rows};
}

function scanBand(suffixDigits, tables) {
  check(suffixDigits >= 1 && suffixDigits <= 20, "unsupported suffix width");
  const unit = (10n ** BigInt(25 - suffixDigits) - 1n) / 9n;
  const prefixes = Array.from({length: 9}, (_, i) => BigInt(i + 1) * unit);
  const band = scanPrefixes(prefixes, suffixDigits, tables);
  band.rows = band.rows.map(({prefix, ...row}) => ({digit: Number(prefix[0]), ...row}));
  return band;
}

const tables = makeTables();
const prior = 831777551199378280428828n;
check(triangle(1289788782087n) === prior, "24-digit input control");
check(digitDifference(prior) === triangle(324346124011n), "24-digit output control");
for (let i = 0; i < 20000; i++) {
  const root = BigInt(i) * 141420091n;
  for (const step of [-1n, 0n, 1n, 10000000001n]) {
    const value = root * root + step;
    if (value < 0n) continue;
    const sign = Math.sign(compareSquare(Number(root), Number(value / BigInt(BASE)), Number(value % BigInt(BASE))));
    check(sign === (step < 0n ? 1 : step > 0n ? -1 : 0), "square boundary");
  }
}
const witnessIndex = 1289788782087n;
const control = scanInterval(witnessIndex - 10n, witnessIndex + 10n, tables);
check(control.hits.some(([n, m, j, d]) => BigInt(n) === witnessIndex && BigInt(m) === prior &&
  BigInt(j) === 324346124011n && BigInt(d) === digitDifference(prior)), "complete detector control");
const upperPrefixes = Array.from({length: 10}, (_, i) => 90900n + BigInt(i));
const report = { minimum: extremum(false), maximum: extremum(true), band: scanBand(20, tables), highBand: scanPrefixes(upperPrefixes, 20, tables) };
console.log(JSON.stringify(report, null, 2));
