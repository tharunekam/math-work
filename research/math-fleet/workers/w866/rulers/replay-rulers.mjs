import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";

const input = readFileSync(process.argv[2]);
const data = JSON.parse(input);
assert.deepEqual([data.lo, data.hi, data.padding], [314, 513, 811]);
assert.equal(Object.keys(data.crops).length, data.hi - data.lo + 1);

function verifyRuler(marks) {
  assert.equal(marks[0], 1);
  for (let i = 0; i < marks.length; i++) {
    assert.ok(Number.isSafeInteger(marks[i]));
    if (i) assert.ok(marks[i] > marks[i - 1]);
  }
  const max = marks.at(-1);
  const differences = new Uint8Array(max);
  const sums = new Uint8Array(2 * max + 1);
  for (let j = 0; j < marks.length; j++) {
    for (let i = 0; i <= j; i++) {
      const sum = marks[j] + marks[i];
      assert.equal(sums[sum], 0, "repeated unordered sum");
      sums[sum] = 1;
      if (i < j) {
        const difference = marks[j] - marks[i];
        assert.equal(differences[difference], 0, "repeated positive difference");
        differences[difference] = 1;
      }
    }
  }
}
for (const marks of Object.values(data.sources)) verifyRuler(marks);
let differences = 0, sums = 0;
const widths = new Map();
for (let m = data.lo; m <= data.hi; m++) {
  const [source, start, offset, width] = data.crops[m];
  const cut = data.sources[source].slice(start, start + m).map(n => n - offset);
  assert.equal(cut.length, m);
  assert.equal(cut.at(-1), width);
  assert.ok(width <= (m - 1) ** 2 - data.padding);
  verifyRuler(cut);
  widths.set(m, width);
  differences += m * (m - 1) / 2;
  sums += m * (m + 1) / 2;
}
const intervals = [];
for (const shift of [811, 5]) {
  const first = (data.lo - 1) ** 2 - shift;
  const last = data.hi ** 2 - 1 - shift;
  for (let n = first; n <= last; n++) {
    const root = Math.floor(Math.sqrt(n + shift));
    assert.ok(root ** 2 <= n + shift && n + shift < (root + 1) ** 2);
    assert.ok(widths.get(root + 1) <= n);
  }
  intervals.push({ shift, first, last, lengths: last - first + 1 });
}
console.log(JSON.stringify({ sha256: createHash("sha256").update(input).digest("hex"),
  orders: [data.lo, data.hi], sources: Object.keys(data.sources).length,
  differences, sums, intervals, outcome: "passed" }, null, 2));
