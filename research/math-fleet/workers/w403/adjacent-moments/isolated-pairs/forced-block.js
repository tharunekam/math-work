'use strict';
const assert = require('node:assert/strict');

function row(start, support) {
  const a = Array(support.length + 1).fill(1n);
  for (const e of support) {
    const w = 1n << BigInt(e);
    for (let j = 0; j + 1 < a.length; j++)
      a[j] += (BigInt(start + j) * w) * a[j + 1];
  }
  return a[0];
}

function run() {
  let comparisons = 0;
  for (let R = 1; R <= 14; R++) {
    const L = 1n << BigInt(R + 1);
    const high = [0, ...Array.from({length:R - 1}, (_, j) => j + 2)];
    const mask = high.reduce((a, n) => a + (1n << BigInt(n)), 0n);
    assert.equal(mask, L - 3n);
    const sum = high.reduce((a, n) => a + n, 0);
    assert.equal(sum, R * (R + 1) / 2 - 1);
    for (let t = 0; t < 64; t++) {
      const T = [R, ...Array.from({length:6}, (_, j) => R+j+1).filter((x,j) => t >> j & 1)];
      const B = 3n * row(4,T);
      for (let p = 0; p < 64; p++) {
        const P = [R, ...Array.from({length:6}, (_, j) => R+j+1).filter((x,j) => p >> j & 1)];
        const W = row(2,P);
        assert.equal(W % L,1n);
        assert.equal(B % L,3n);
        assert.equal((B + W * mask) % L,0n);
        const K = 2 * R + 10;
        const Q = P.concat(high.map(j => K + j));
        const modulus = 1n << BigInt(K + R + 1);
        assert.equal((row(1,Q) - row(1,P) - (W*mask << BigInt(K))) % modulus,0n);
        const f = Array.from({length:R},(_,i) => BigInt(i+1)).reduce((a,b)=>a*b,1n);
        assert.ok(row(1,Q) >= f * row(1,P) * (1n << BigInt(R*K+sum)));
        comparisons++;
      }
    }
  }
  for (let R = 4; R <= 200; R++) {
    const u = 1n << BigInt(R);
    const T = [R, R+1];
    const P = [R, R+3, 2*R+3];
    const e = 3*R+4;
    const A = row(3,T), B = 3n * row(4,T);
    assert.equal(A,1n + 9n*u + 24n*u*u);
    assert.equal(B,3n + 36n*u + 120n*u*u);
    assert.equal(row(1,P) - A,(9n + 24n*u) << BigInt(e));
    const mask = (1n << BigInt(R+1)) - 9n;
    const extra = Array.from({length:R+1},(_,j)=>j).filter(j=>j!==3);
    assert.equal(extra.reduce((z,j)=>z+(1n<<BigInt(j)),0n),mask);
    assert.equal(extra.reduce((z,j)=>z+e+j,0),R*e+R*(R+1)/2-3);
  }
  return {leastExponents:[1,14], supportsPerExponentPerSide:64,
          comparisons, lowerAdjacentIdentities:[4,200]};
}
if (require.main === module) console.log(JSON.stringify(run()));
module.exports = {row,run};
