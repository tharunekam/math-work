'use strict';
function verify(receipt) {
  function prime(p) {
    if (p < 2n) return false;
    if (p % 2n === 0n) return p === 2n;
    for (let d = 3n; d*d <= p; d += 2n) if (p%d === 0n) return false;
    return true;
  }
  function power(base, exponent, modulus) {
    let result = 1n;
    for (const bit of exponent.toString(2)) {
      result = result*result%modulus;
      if (bit === '1') result = result*base%modulus;
    }
    return result;
  }
  const allowed = new Set([1,5,19,23]);
  const seen = new Set();
  let factors = 0;
  for (const [i,row] of receipt.rows.entries()) {
    const k = BigInt(row.k);
    if (k !== BigInt(2*i+1)) throw Error("omitted residue class");
    const n = (k**4n + 1n) / 2n;
    let reconstructed = 1n, total = 0, last = 1n;
    for (const f of row.factors) {
      const p = BigInt(f.p);
      if (p <= last || !prime(p) || p%8n !== 1n || !Number.isSafeInteger(f.v) || f.v < 1) throw Error("invalid factorization");
      if (!Number.isInteger(f.e) || f.e < 0 || f.e > 7 || power(k,4n,p) !== p-1n ||
          power(k,BigInt(f.e),p) !== power(3n,(p-1n)/8n,p)) throw Error("invalid character");
      reconstructed *= p**BigInt(f.v);
      total += f.e*f.v;
      last = p;
      seen.add(f.p);
      factors++;
    }
    if (reconstructed !== n || total%8 !== row.oct || receipt.by24[row.k%24] !== row.oct ||
        (row.oct === 0) !== allowed.has(row.k%24)) throw Error("row mismatch");
  }
  if (receipt.rows.length !== 192 || receipt.modulus !== 384) throw Error("incomplete period");
  return {verified: true, period:384, rows:192, primeFactorsWithDistinctRows:factors,
    distinctPrimes:seen.size, zeroClassesMod24:[1,5,19,23]};
}
console.log(JSON.stringify(verify(require('./factorizations.json')), null, 2));
