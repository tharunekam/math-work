"use strict";

function assert(ok, label) {
  if (!ok) throw Error(label);
}

function factorials(n) {
  const f = [1n];
  for (let i = 1; i <= n; ++i) f.push(f[i - 1] * BigInt(i));
  return f;
}

function verify(exponents) {
  const h = exponents.length, R = exponents[0], h1 = BigInt(h + 1);
  const M = 1n << BigInt(R), p = BigInt(h + 2);
  const w = exponents.map(i => 1n << BigInt(i));
  const f = factorials(h + 3), e = Array(h + 1).fill(0n);
  e[0] = 1n;
  for (const x of w) for (let j = h; j > 0; --j) e[j] += x * e[j - 1];
  const W = [0n];
  for (let d = 1; d <= 4; ++d) {
    W[d] = e.reduce((s,v,j) => s + f[d+j-1] / f[d-1] * v, 0n);
  }
  const xNum = W[3] - W[1] + 6n * M * W[4], den = W[2];
  const D = (2n*M*p*(p+1n)+p)*den - 2n*xNum;
  const cap = w[h-1], recip = w.reduce((s,x) => s + cap/x, 0n);
  assert(recip*M >= cap && 2n*recip*M < 3n*cap, "two initial bits");
  let checkD = 0n, expectedK = 0n;
  for (let k = 0; k <= h; ++k) {
    const K = BigInt(k), j = h-k, z = e[j]*f[j+1];
    if (k < h) assert(e[j-1]*f[j]*cap*h1 <= z*recip, "consecutive missing-count mass");
    checkD += z * (2n*M*K*(2n*h1+3n-K)+K) + 2n*(z/BigInt(j+1));
    expectedK += K*z;
  }
  assert(checkD === D, "four-moment identity");
  assert(expectedK*(cap*h1-recip) <= den*recip, "geometric tail bound");
  assert(4n*den < D && D < (h>=8?8n:12n)*den, "rounding bounds");
  assert(xNum % den !== 0n || ((xNum/den) & (xNum/den-1n)) !== 0n, "single-exchange exclusion");
}

function main() {
  let small = 0, large = 0, largest = 0;
  for (const R of [1,2,5,17]) {
    for (let bits = 1; bits < (1<<11); ++bits) {
      const H = [R];
      for (let j=0;j<11;++j) if ((bits>>j)&1) H.push(R+2+j);
      if (H.length%2) continue;
      verify(H); ++small;
    }
  }
  for (const R of [1,2,11,67]) {
    for (const h of [2,4,6,8,16,32,64]) for (const profile of [0,1,2,3]) {
      const H=[R];
      for (let j=1;j<h;++j) H.push(R+1+(profile===0?j:profile===1?7*j:profile===2?j*j:2*j+Math.floor(j/3)));
      verify(H); ++large;
      largest=Math.max(largest,H[h-1]);
    }
  }
  return {binaryPrefixProfiles:small,growthProfiles:large,largestTestedExponent:largest,
    roundedValueForEvenHAtLeastEight:6,excludedSmallEvenH:[2,4,6]};
}

if (!module.parent) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
