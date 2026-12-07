import assert from "node:assert/strict";

function drive(word, time, period) {
  return (word >>> (time % period)) & 1;
}

function futureTrace(seed, word, period, start, horizon) {
  let row = seed;
  let trace = 0;
  for (let time = 0; time < start + horizon; time++) {
    if (time >= start) trace |= (row & 1) << (time - start);
    row = (row >>> 1) ^ (row | ((row << 1) | drive(word, time, period)));
  }
  return trace;
}

function wordMasks(word, period, start, horizon) {
  let active = 0;
  let required = 0;
  for (let t = 0; t < horizon; t++) {
    active |= drive(word, start + t, period) << t;
    required |= (1 ^ drive(word, start + t + 1, period)) << t;
  }
  return { active, required };
}

function test(period, m, k) {
  const start = k * period;
  const horizon = m * period;
  const rows = 2 ** horizon;
  const alphabet = 2 ** m;
  const words = 2 ** period;
  const prefixCount = 2 ** start;
  const extensions = prefixCount * rows;
  const pairsPerPrefix = (alphabet + 1) ** period - alphabet ** period;
  const masks = Array.from({ length: words }, (_, z) => wordMasks(z, period, start, horizon));
  let goodExtensions = 0;
  let missedPairs = 0;
  let minGood = rows;
  let maxGood = 0;
  const examples = [];

  for (let prefix = 0; prefix < prefixCount; prefix++) {
    let good = 0;
    let missed = 0;
    let first = -1;
    for (let extension = 0; extension < rows; extension++) {
      const seed = prefix | (extension << start);
      let allWords = true;
      for (let word = 1; word < words; word++) {
        const { active, required } = masks[word];
        const trace = futureTrace(seed, word, period, start, horizon);
        if (((trace ^ required) & active) === 0) {
          allWords = false;
          missed++;
        }
      }
      if (allWords) {
        good++;
        if (first === -1) first = extension;
      }
    }
    assert.equal(missed, pairsPerPrefix);
    assert(rows - good <= missed);
    if (alphabet >= 2 * period) assert(good > 0 && first !== -1);
    minGood = Math.min(minGood, good);
    maxGood = Math.max(maxGood, good);
    goodExtensions += good;
    missedPairs += missed;
    if (prefix < 4) examples.push([prefix, good, first]);
  }
  return {
    period, periodsInWindow: m, prefixPeriods: k, prefixCount, extensions,
    goodExtensions, minGood, maxGood, missedPairs, pairsPerPrefix, examples,
  };
}

const cases = [];
for (let p = 1; p <= 5; p++) {
  for (let k = 0; k <= 3; k++) {
    for (let m = 0; m <= 4; m++) {
      if ((m + k) * p <= 15) cases.push(test(p, m, k));
    }
  }
}
const result = {
  cases,
  prescribedPrefixes: cases.reduce((n, row) => n + row.prefixCount, 0),
  testedExtensions: cases.reduce((n, row) => n + row.extensions, 0),
  missedPairs: cases.reduce((n, row) => n + row.missedPairs, 0),
};
console.log(JSON.stringify(result, null, 2));
