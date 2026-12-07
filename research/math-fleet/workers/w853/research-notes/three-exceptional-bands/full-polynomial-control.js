"use strict";
// Independent exact full-matrix control with one wide base-2 digit per polynomial coefficient.
function permutationPolynomial(n, sizes, width) {
  const radix = n + 1;
  const values = Array(n).fill(0);
  sizes.forEach((size, i) => { values[n-size] = 3-i; });
  const used = Array(1 << n).fill(0n);
  used[0] = 1n;
  for (let mask = 0; mask < (1 << n) - 1; mask++) {
    if (used[mask] === 0n) continue;
    let row = 0;
    for (let t = mask; t; t &= t - 1) row++;
    const weighted = [used[mask]];
    for (const power of [1, radix, radix*radix]) {
      weighted.push(weighted.at(-1) + (used[mask] << BigInt(width * power)));
    }
    for (let col = 0; col < n; col++) {
      const bit = 1 << col;
      if (col === row || (mask & bit)) continue;
      used[mask | bit] += weighted[values[Math.abs(col-row)]];
    }
  }
  return used.at(-1);
}

function auditOrder(n) {
  let bound = 4n ** BigInt(n);
  for (let i = 2; i <= n; i++) bound *= BigInt(i);
  const width = bound.toString(2).length;
  const mask = (1n << BigInt(width)) - 1n;
  const radix = n + 1, natural = permutationPolynomial(n, [1,2,3], width);
  const slots = [];
  for (let s = 0; s <= n; s++) for (let t = 0; t <= n-s; t++) for (let u = 0; u <= n-s-t; u++) {
    const shift = BigInt(width * (s + radix*t + radix*radix*u));
    slots.push([shift, (natural >> shift) & mask]);
  }
  let triples = 0, strict = 0;
  for (let a = 1; a < n; a++) for (let b = 1; b < n; b++) for (let c = 1; c < n; c++) {
    if (a === b || a === c || b === c) continue;
    const value = permutationPolynomial(n,[a,b,c],width);
    for (const [shift, low] of slots) {
      const high = (value >> shift) & mask;
      if (high < low) throw Error("coefficient counterexample " + JSON.stringify([n,a,b,c,String(shift)]));
      if (high > low) strict++;
    }
    triples++;
  }
  return {n, triples, coefficientsPerTriple:slots.length, coefficientComparisons:triples*slots.length,
    strictComparisons:strict, digitWidth:width};
}
module.exports = {auditOrder};
if (require.main === module) console.log(JSON.stringify(auditOrder(Number(process.argv[2])), null, 2));
