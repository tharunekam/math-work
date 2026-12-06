"use strict";

function proveTerminalExamples() {
  function gcd(a, b) {
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function fraction(n, d = 1n) {
    if (d === 0n) throw Error("zero denominator");
    if (d < 0n) [n, d] = [-n, -d];
    const divisor = gcd(n, d);
    return [n / divisor, d / divisor];
  }
  const add = (x, y) => fraction(x[0]*y[1] + y[0]*x[1], x[1]*y[1]);
  const mul = (x, y) => fraction(x[0]*y[0], x[1]*y[1]);
  function twos(x) {
    if (!x) return Infinity;
    let count = 0;
    while (x % 2n === 0n) { count++; x /= 2n; }
    return count;
  }
  function valuation([a, b]) { return twos(a) - twos(b); }
  function value(coefficients, x) {
    return coefficients.reduce((sum, y) => add(mul(sum, x), y), fraction(0n));
  }
  function rootCoefficients(k, b) {
    const a = Array(k+1).fill(0n);
    a[0] = 1n;
    for (let i = 1; i <= b*k; i++) {
      for (let j = Math.min(i,k); j > 0; j--) a[j] += BigInt(i)*a[j-1];
    }
    const coefficients = [fraction(1n)];
    for (let n = 1; n <= k; n++) {
      let total = fraction(0n);
      for (let j = 1; j <= n; j++) {
        const h = BigInt((b+1)*j-b*n);
        total = add(total, mul(fraction(h*a[j]), coefficients[n-j]));
      }
      coefficients.push(mul(total, fraction(1n, BigInt(b*n))));
    }
    return coefficients;
  }
  let pairCount = 0, integerInputs = 0, centerChecks = 0, exactLowerObserved = 0;
  for (const k of [4,8,16,32]) for (const b of [1,3,5,7,9,11,13,15,17]) {
    const full = rootCoefficients(k,b), half = rootCoefficients(k/2,2*b);
    if (valuation(value(full, fraction(-BigInt(k*b+1),2n))) !== -k)
      throw Error("half-integer center at k,b="+[k,b]);
    centerChecks++;
    const denominator = BigInt(b)**BigInt(k) *
      Array.from({length:k},(_,i)=>BigInt(i+1)).reduce((x,y)=>x*y,1n);
    for (let j = 0; j <= k; j++) {
      const [n,d] = full[j];
      if (denominator % d || (n<0n?-n:n) > d*BigInt(2*(k*b)**2)**BigInt(j))
        throw Error("coefficient denominator or size at k,b,j="+[k,b,j]);
    }
    let attained = false;
    for (let p = -50; p <= 50; p++) {
      const argument = fraction(BigInt(p));
      const v = valuation(value(full,argument));
      const vHalf = valuation(value(half,argument));
      if (v < k-1 || vHalf !== k/2-2 || v === 2*vHalf)
        throw Error("root valuation at k,b,p="+[k,b,p]);
      if (v === k-1) attained = true;
      integerInputs++;
    }
    if (attained) exactLowerObserved++;
    pairCount++;
  }
  let deletionPatterns = 0, floorChecks = 0;
  for (const k of [4,8,16]) {
    for (let mask = 0; mask < 2**k; mask++) {
      const segments = [0];
      for (let i=0; i<k; i++) {
        if ((mask & 2**i) !== 0) segments.push(0);
        else segments[segments.length-1]++;
      }
      const deleted = segments.length-1;
      for (let d = 2; d <= k; d *= 2) {
        const loss = Math.floor(k/d) - segments.reduce((s,u)=>s+Math.floor(u/d),0);
        if (loss > deleted) throw Error("floor loss at k,mask,d="+[k,mask,d]);
        floorChecks++;
      }
      deletionPatterns++;
    }
  }
  return {pairCount,integerInputs,centerChecks,exactLowerObserved,
          deletionPatterns,floorChecks};
}

process.stdout.write(JSON.stringify(proveTerminalExamples(), null, 2) + "\n");
