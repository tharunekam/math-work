import assert from "node:assert/strict";
import { createHash } from "node:crypto";

function population(value) {
  value -= (value >>> 1) & 0x55555555;
  value = (value & 0x33333333) + ((value >>> 2) & 0x33333333);
  return (((value + (value >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function checkBounds(period, width, extra, full, isolated, rotated, overlaps) {
  const p = BigInt(period);
  const x = 2n ** BigInt(width);
  const e = BigInt(extra);
  const g = BigInt(full);
  const lowerDegree = x ** (p - 3n);
  assert.equal(BigInt(isolated), (x - 1n) ** p);
  assert.equal(full + extra, isolated);
  assert(rotated.every(n => BigInt(n) === (x - 1n) ** (p - 2n)));
  assert(overlaps.every(row => row.every(n => BigInt(n) <= lowerDegree)));
  assert(p * (x - 1n) ** (p - 2n) <= e + p * (p - 1n) * lowerDegree);
  assert(e <= p * (x + 1n) ** (p - 2n));
  if (2n * p <= x) {
    const leading = p * x ** (p - 2n);
    const error = 2n * p * p * lowerDegree;
    const allIsolated = (x - 1n) ** p;
    assert(leading <= e + error && e <= leading + error);
    assert(g + leading <= allIsolated + error && allIsolated <= g + leading + error);
  }
  const choose2 = p * (p - 1n) / 2n;
  const choose3 = p * (p - 1n) * (p - 2n) / 6n;
  const lower = p * (p - 1n) + p * (p - 2n);
  const upper = p * (p - 2n) * 2n ** (p - 3n);
  const predicted = x ** p + choose2 * x ** (p - 2n);
  const measured = g + p * x ** (p - 1n) + p * x ** (p - 2n);
  assert(measured <= predicted + lower * lowerDegree);
  assert(predicted <= measured + (upper + choose3) * lowerDegree);
  return String(measured - predicted);
}

function test(p, m) {
  const h = p * m;
  const x = 2 ** m;
  const rowCount = 2 ** h;
  const wordCount = 2 ** p;
  const doubleWords = Array.from({ length: p }, (_, r) => (1 << r) | (1 << ((r + 1) % p)));
  const phases = Array.from({ length: wordCount }, (_, w) =>
    Array.from({ length: h + 1 }, (_, t) => (w >> (t % p)) & 1));
  const rotated = new Array(p).fill(0);
  const overlaps = Array.from({ length: p }, () => new Array(p).fill(0));
  let full = 0;
  let isolated = 0;
  let extra = 0;
  let work = 0;

  for (let base = 0; base < rowCount; base += 32) {
    const initial = new Int32Array(h);
    for (let j = 0; j < h; j++) {
      for (let lane = 0; lane < 32; lane++) {
        initial[j] |= (((base + lane) >> j) & 1) << lane;
      }
    }
    function survivors(word) {
      const triangle = initial.slice();
      const inputs = phases[word];
      let live = -1;
      for (let t = 0; t < h && live !== 0; t++) {
        if (inputs[t]) live &= inputs[t + 1] ? ~triangle[0] : triangle[0];
        let east = inputs[t] ? -1 : 0;
        for (let j = 0; j < h - t - 1; j++) {
          const center = triangle[j];
          triangle[j] = triangle[j + 1] ^ (center | east);
          east = center;
          work++;
        }
      }
      return live;
    }
    const singles = Array.from({ length: p }, (_, r) => survivors(1 << r));
    const good = ~singles.reduce((a, b) => a | b, 0);
    isolated += population(good);
    const doubles = doubleWords.map(survivors);
    for (let r = 0; r < p; r++) {
      rotated[r] += population(good & doubles[r]);
      for (let s = r + 1; s < p; s++) overlaps[r][s] += population(doubles[r] & doubles[s]);
    }
    let invalid = ~good;
    for (let z = 1; z < wordCount; z++) {
      if (z & (z - 1)) invalid |= survivors(z);
    }
    full += population(~invalid);
    extra += population(good & invalid);
  }

  return {
    p, m, rows: rowCount, full, isolated, extra,
    tripleTermRemainder: checkBounds(p, m, extra, full, isolated, rotated, overlaps),
    maximalTwoWordOverlap: Math.max(...overlaps.flat()),
    overlapBound: x ** (p - 3),
    individualRotated: rotated[0],
    packedCellUpdates: work,
  };
}

const cases = [];
for (let p = 3; p <= 9; p++) {
  const largestWidth = p === 4 ? 20 : 18;
  for (let m = 2; p * m <= largestWidth; m++) cases.push(test(p, m));
}
const result = {
  cases,
  initialRows: cases.reduce((sum, c) => sum + c.rows, 0),
  packedCellUpdates: cases.reduce((sum, c) => sum + c.packedCellUpdates, 0),
  digest: createHash("sha256").update(JSON.stringify(cases)).digest("hex"),
};
console.log(JSON.stringify(result, null, 2));
