"use strict";

// Each fixed pattern up to Q has common probability denominator product_{p<=Q} p.
// weight is the product of p-1 over its unselected primes.
function primesThrough(Q) {
  const primes = [];
  for (let n = 2; n <= Q; n++) {
    if (primes.every(p => p*p > n || n % p !== 0)) primes.push(n);
  }
  return primes;
}

function less(a, b) {
  return a.num*b.den < b.num*a.den;
}

function sortedHalf(primes) {
  let atoms = [{num:1n, den:1n, weight:1n}];
  for (const prime of primes) {
    const p = BigInt(prime), pm = p-1n;
    const taken = atoms.map(a => ({num:a.num*pm, den:a.den*p, weight:a.weight}));
    const absent = atoms.map(a => ({num:a.num, den:a.den, weight:a.weight*pm}));
    const merged = [];
    let i = 0, j = 0;
    while (i < taken.length || j < absent.length) {
      if (j === absent.length || (i < taken.length && less(taken[i], absent[j]))) {
        merged.push(taken[i++]);
      } else {
        merged.push(absent[j++]);
      }
    }
    atoms = merged;
  }
  return atoms;
}

function exactBins(Q) {
  if (!Number.isSafeInteger(Q) || Q < 4) throw Error("Q must be an integer at least 4");
  const primes = primesThrough(Q);
  const denominator = primes.reduce((a,p) => a*BigInt(p), 1n);
  // All eight queried bins are strictly above 2/3 when Q >= 4.
  // Each hit requires both these primes to be absent, of weight 1*2.
  const odd = primes.filter(p => p > 3);
  const left = sortedHalf(odd.filter((_,i) => i%2 === 0));
  const right = sortedHalf(odd.filter((_,i) => i%2 === 1));
  const cumulative = [0n];
  for (const a of right) cumulative.push(cumulative[cumulative.length-1]+a.weight);

  const countBelow = [];
  for (let j = -4; j <= 4; j++) {
    const top = 12n*BigInt(Q)+BigInt(j), bottom = 16n*BigInt(Q);
    let n = right.length, w = 0n;
    for (const a of left) {
      while (n > 0 && a.num*right[n-1].num*bottom >= a.den*right[n-1].den*top) n--;
      w += a.weight*cumulative[n];
    }
    countBelow.push(2n*w);
  }
  return {
    Q, oddFree:odd.length, commonDenominator:String(denominator),
    massNumerators:countBelow.slice(1).map((v,i) => String(v-countBelow[i]))
  };
}

// Direct full-product check, independently assigns each leaf to the half-open bin.
function directBins(Q) {
  const primes = primesThrough(Q);
  const weights = Array(8).fill(0n);
  function visit(i, num, den, weight) {
    if (i < primes.length) {
      const p = BigInt(primes[i]);
      visit(i+1, num, den, weight*(p-1n));
      visit(i+1, num*(p-1n), den*p, weight);
      return;
    }
    const shift = 16n*BigInt(Q)*num - 12n*BigInt(Q)*den;
    if (shift < -4n*den || shift >= 4n*den) return;
    const bin = Number((shift+4n*den)/den);
    weights[bin] += weight;
  }
  visit(0,1n,1n,1n);
  return weights.map(String);
}

const cutoffs = [31,47,61,73,89,103,113,127,137,149,157,167];
function report() {
  return cutoffs.map(Q => {
    const row = exactBins(Q);
    if (Q <= 61 && JSON.stringify(row.massNumerators) !== JSON.stringify(directBins(Q))) {
      throw Error("Direct enumeration disagrees at Q="+Q);
    }
    return row;
  });
}

if (typeof module !== "undefined") {
  module.exports = {exactBins, directBins, report};
  if (require.main === module) console.log(JSON.stringify(report(), null, 2));
}
