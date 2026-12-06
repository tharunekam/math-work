"use strict";

// Exact verification for the tail in EpochLattice.md. Run with Node.js.
const fs = require("node:fs");
const path = require("node:path");

function extendLattice(seed) {
  const prime = 163561;
  const generator = 7;
  const oldPrime = 27511871n;
  const stride = 4n * oldPrime;
  const finalRow = 61;
  const firstRow = 51;
  const expectedHorizon = 2946410802716112900n;
  const check = (condition, message) => { if (!condition) throw new Error(message); };
  check(BigInt(seed.prefix_max_diameter) < oldPrime && seed.marks === 27522116, "old prefix");
  const obsolete = seed.terminal_rows.filter(([j]) => j >= firstRow);
  check(obsolete.length === 11 && obsolete.every(row => row[3] === 1), "singleton tail");
  const initialCount = seed.marks - obsolete.length;
  let count = initialCount;
  let pairs = BigInt(seed.within_row_pairs);
  let power = 1;
  const period = prime - 1;
  const marks = [];
  const seen = new Uint8Array(prime);
  for (let i = 0; i < period; i++) {
    check(power > 0 && !seen[power], "primitive root orbit");
    seen[power] = 1;
    const coefficient = ((i - power) % period + period) % period;
    const a = power + prime * coefficient;
    check(a % prime === power && a % period === i && a < prime * period, "CRT label");
    marks.push(a);
    power = (power * generator) % prime;
  }
  check(power === 1, "orbit period");
  marks.sort((a,b) => a-b);
  let lower = 0, mark = 0, lastMark = 0n, checks = 0;
  const rows = [];
  for (let j = firstRow; j <= finalRow; j++) {
    const start = 1n << BigInt(j);
    const end = j === finalRow ? expectedHorizon : 2n * start - 1n;
    const upper = lower + Number((end - start) / stride + 1n);
    const first = mark;
    const anchor = marks[first];
    check(anchor >= lower && anchor < upper, "empty compressed bin");
    while (mark < marks.length && marks[mark] < upper) {
      const x = start + stride * BigInt(marks[mark] - anchor);
      check(x <= end && x > lastMark, "coordinate bounds");
      if (x > start) {
        const square = (BigInt(j + 1) * BigInt(count)) ** 2n;
        check(x - 1n <= square, "pre-mark cutoff");
        checks++;
      }
      count++;
      mark++;
      lastMark = x;
    }
    const size = mark - first;
    pairs += BigInt(size) * BigInt(size - 1) / 2n;
    check(end <= (BigInt(j + 1) * BigInt(count)) ** 2n, "row end cutoff");
    checks++;
    rows.push([j, size]);
    lower = upper;
  }
  check(mark === marks.length && expectedHorizon === (62n * BigInt(count)) ** 2n, "maximal cutoff");
  check(expectedHorizon + 1n < (1n << 62n), "next cutoff stays in row 61");
  return {horizon:expectedHorizon.toString(),first_failure:(expectedHorizon+1n).toString(),marks:count,
    unique_within_row_pairs:pairs.toString(),largest_coordinate:lastMark.toString(),tail_cutoffs_checked:checks,tail_rows:rows};
}

const seed = JSON.parse(fs.readFileSync(path.join(__dirname, "RulerEpochReceipt.json"), "utf8"));
console.log(JSON.stringify(extendLattice(seed), null, 2));
