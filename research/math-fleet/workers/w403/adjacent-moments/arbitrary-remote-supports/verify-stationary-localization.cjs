'use strict';

const {census} = require('./verify-gap-parts-65535.cjs');
const {createHash} = require('node:crypto');

function valuation(n) {
  if (n === 0n) throw Error('zero has no finite valuation');
  return (n & -n).toString(2).length - 1;
}

function oddFactorial(n) {
  let product = 1n;
  for (let i = 1n; i <= n; i++) product *= i >> BigInt(valuation(i));
  return product;
}

function moment(d, exponents) {
  const sums = [1n];
  for (const e of exponents) {
    sums.push(0n);
    for (let j = sums.length - 1; j > 0; j--) sums[j] += sums[j-1] << BigInt(e);
  }
  let value = 1n, rising = 1n;
  for (let j = 1; j < sums.length; j++) {
    rising *= d + BigInt(j-1);
    value += rising * sums[j];
  }
  return value;
}

function checkLocalizations() {
  let checks = 0;
  const masks = [[], [1], [3,6], [2,7,11], [1,5,9,14]];
  for (let A = 3; A <= 8; A++) {
    const K = 1n << BigInt(A);
    for (let g = 2n; g < K; g += 2n) {
      const F = oddFactorial(g-1n);
      const f = oddFactorial(K+g-1n) / oddFactorial(K-1n);
      const h = (g-1n).toString(2).length-1;
      for (const E of masks) for (const D of masks) {
        const exact = (F*moment(g,E)-1n) - (f*moment(K+g,E)-moment(K,D));
        if (valuation(exact) !== A-h) throw Error('localization identity');
        checks++;
      }
    }
  }
  return checks;
}

function passesMass(order, distance, A) {
  const numerator = (271828n * order*(order-1n)) ** 32n;
  const denominator = (800000n * distance) ** 32n;
  let lower = numerator.toString(2).length - denominator.toString(2).length;
  if (numerator < (denominator << BigInt(lower))) lower--;
  return BigInt(lower) * distance < 32n * (order+BigInt(A)+1n);
}

function refine() {
  const base = census(65535), totals = {input:0, limiting:0, near:0, globalFailures:0,massFailures:0};
  const masks = [], counts = {};
  for (const row of base.table) {
    const u = BigInt(row.u), h0 = (u-1n).toString(2).length;
    let mask = 0;
    for (const s of row.exponents) {
      totals.input++;
      if (s === 1 || s <= row.firstFailingPrecision-2) {
        totals.limiting++;
      } else {
        if (row.firstFailingPrecision <= 5) { totals.globalFailures++; continue; }
        const A = s + h0 + row.firstFailingPrecision-2;
        const K = 1n << BigInt(A), g = u << BigInt(s);
        if (!passesMass(K-1n,g-2n,A) && !passesMass(K-3n,g+2n,A)) {
          totals.massFailures++; continue;
        }
        totals.near++;
      }
      mask += 2**s;
    }
    masks.push(mask.toString(16));
    const size = mask.toString(2).replaceAll('0','').length;
    counts[size] = (counts[size] || 0) + 1;
  }
  const word = masks.join('\n') + '\n';
  return {allScalePairs:totals.limiting+totals.near,totals,countHistogram:counts,localizationIdentities:checkLocalizations(),maskSHA256:createHash('sha256').update(word).digest('hex')};
}
module.exports = {refine};
if (require.main === module) console.log(JSON.stringify(refine(),null,2));
