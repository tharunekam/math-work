'use strict';
const fs = require('node:fs');
const { createHash } = require('node:crypto');

function verifySidon(marksText, numeratorText, denominatorText, horizon) {
  const lines = marksText.replace(/\r?\n$/, '').split(/\r?\n/);
  if (lines.length !== 2 ** horizon + 1 || !lines.every(line => /^\d+$/.test(line))) {
    throw Error('Expected 2^horizon+1 nonnegative decimal marks, one per line');
  }
  const marks = lines.map(BigInt);
  if (marks.some((mark, i) => i > 0 && mark <= marks[i - 1])) {
    throw Error('Marks must be strictly increasing');
  }
  const numerator = BigInt(numeratorText);
  const denominator = BigInt(denominatorText);
  if (numerator <= 0n || denominator <= 0n) throw Error('Coefficient must be positive');

  let maxRank = 0;
  let maxNum = 0n;
  let maxDen = 1n;
  for (let k = 0; k <= horizon; ++k) {
    const num = marks[2 ** k];
    const den = BigInt(k + 1) * 4n ** BigInt(k);
    if (num * denominator > den * numerator) throw Error('Cap exceeded at k=' + k);
    if (num * maxDen > maxNum * den) {
      maxRank = k;
      maxNum = num;
      maxDen = den;
    }
  }
  const pairCount = marks.length * (marks.length + 1) / 2;
  const maxSum = 2n * marks[marks.length - 1];
  const fitsDouble = maxSum <= BigInt(Number.MAX_SAFE_INTEGER);
  const fitsUint64 = maxSum < 2n ** 64n;
  const sums = fitsDouble ? new Float64Array(pairCount) :
    fitsUint64 ? new BigUint64Array(pairCount) : new Array(pairCount);
  const values = fitsDouble ? marks.map(Number) : marks;
  let pos = 0;
  for (let i = 0; i < values.length; ++i) {
    for (let j = i; j < values.length; ++j) sums[pos++] = values[i] + values[j];
  }
  if (fitsUint64) sums.sort();
  else sums.sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
  for (let i = 1; i < pairCount; ++i) {
    if (sums[i] === sums[i - 1]) throw Error('Repeated unordered sum ' + sums[i]);
  }
  let a = maxNum;
  let b = maxDen;
  while (b !== 0n) [a, b] = [b, a % b];
  return {
    horizon, marks: marks.length, last_mark: marks[marks.length - 1].toString(),
    unordered_sums_including_doubles: pairCount, distinct_unordered_sums: pairCount,
    maximum_ratio: (maxNum / a).toString() + '/' + (maxDen / a).toString(),
    first_maximizing_k: maxRank,
  };
}

const [path, numerator, denominator, horizonText] = process.argv.slice(2);
const source = fs.readFileSync(path);
const result = verifySidon(source.toString('utf8'), numerator, denominator, Number(horizonText));
result.sha256 = createHash('sha256').update(source).digest('hex');
console.log(JSON.stringify(result, null, 2));
