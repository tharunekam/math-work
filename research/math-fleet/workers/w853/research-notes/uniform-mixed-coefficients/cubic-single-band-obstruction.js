'use strict';
// Reproduce with node cubic-single-band-obstruction.js. All coefficients are integers.
function factorials(n) {
  const f = [1n];
  for (let i = 1; i <= n; ++i) f.push(f[i - 1] * BigInt(i));
  return f;
}
function avoid(q, r, f) {
  let total = 0n, choose = 1n;
  for (let i = 0; i <= r; ++i) {
    total += (i % 2 ? -1n : 1n) * choose * f[q - i];
    if (i < r) choose = choose * BigInt(r - i) / BigInt(i + 1);
  }
  return total;
}
function closed(n, f) {
  const N = BigInt(n);
  const [a,b,c] = [4,5,6].map(v => avoid(n - 3,n - v,f));
  const matched = 3n*(N-2n)*a + (N-2n)*(N-4n)*c;
  const other = (N-2n)*a + 4n*(N-4n)*b + (N-4n)*(N-6n)*c;
  const high = N*matched, low = (N+2n)*other;
  const difference = 6n*(N-2n)*a + 2n*(N-4n)*((N+6n)*(c-b) - (N-2n)*(b-a));
  if (c-b < b-a || b<a || a<=0n || difference!==high-low || difference<=0n) throw Error('formula '+n);
  return {high,low,difference};
}
function direct(n) {
  // Per subset, store [x^i y^j] for 0 <= i <= 1, 0 <= j <= 3.
  const count = 1 << n, dp = Array.from({length:count},()=>Array(8).fill(0n));
  const size = new Uint8Array(count);
  dp[0][0] = 1n;
  for (let mask = 0; mask < count-1; ++mask) {
    if (mask) size[mask] = size[mask >> 1] + (mask & 1);
    const row = size[mask], src = dp[mask];
    for (let col = 0; col<n; ++col) {
      const bit = 1 << col;
      if (col===row || (mask & bit)) continue;
      const dst = dp[mask | bit], distance = Math.abs(row-col);
      for (let k = 0; k<8; ++k) dst[k] += src[k];
      if (distance===n/2) {
        for (let k = 0; k<8; ++k) if ((k&3)<3) dst[k+1] += src[k];
      } else if (distance===n/2-1) {
        for (let k = 0; k<4; ++k) dst[k+4] += src[k];
      }
    }
  }
  const ending = dp[count-1];
  return {high:6n*ending[3],low:2n*ending[6]};
}
function run() {
  const f = factorials(512), samples = [];
  for (let n=6;n<=512;n+=2) {
    const v = closed(n,f);
    if (n<=16) {
      const d = direct(n);
      if (v.high!==d.high || v.low!==d.low) throw Error('independent subset DP '+n);
      samples.push({n, matchedCubed:v.high.toString(), adjacentTimesMatchedSquared:v.low.toString(), difference:v.difference.toString()});
    }
  }
  return {directEvenOrders:[6,8,10,12,14,16], formulaEvenOrders:{first:6,last:512,count:254}, samples};
}
console.log(JSON.stringify(run(),null,2));
