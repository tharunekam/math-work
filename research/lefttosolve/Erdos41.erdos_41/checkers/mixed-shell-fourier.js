"use strict";
const assert = require("node:assert/strict");

function mult(a, b) { return [a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]]; }
function conj(a) { return [a[0], -a[1]]; }
function sq(a) { return a[0]*a[0] + a[1]*a[1]; }

function run() {
  const A = [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566];
  const sums = new Set();
  for (let i=0; i<A.length; i++) for (let j=i; j<A.length; j++)
    for (let k=j; k<A.length; k++) {
      const v = A[i]+A[j]+A[k];
      assert.ok(!sums.has(v)); sums.add(v);
    }
  const H = [A.slice(1,4), A.slice(4,8), A.slice(8,13)];
  const shift = (a, k) => [1 + (a+k)%6, 1 + (2*a+3*k)%5];
  const supports = new Set(), observations = [];
  for (let j=0; j<H.length; j++) {
    const high = H[j];
    const old = A.filter((a, i) => !high.includes(a) && (i+j)%4 !== 3);
    const c = new Map();
    for (const x of old) for (const y of high) for (const z of high) {
      if (y===z) continue;
      const t=x+y-z;
      assert.ok(!A.includes(t)); assert.ok(!c.has(t)); assert.ok(!supports.has(t));
      c.set(t, mult(shift(x,j), mult(shift(y,j+1),conj(shift(z,j+2)))));
    }
    const getNorm = (row, k) => row.reduce((a,x)=>a+sq(shift(x,k)),0);
    const diag = high.reduce((a,x)=>a+sq(shift(x,j+1))*sq(shift(x,j+2)),0);
    const predicted = getNorm(old,j)*(getNorm(high,j+1)*getNorm(high,j+2)-diag);
    let actual = 0;
    for (const [t,w] of c) { actual+=sq(w); supports.add(t); }
    assert.equal(actual,predicted);
    observations.push({old:old.length,high:high.length,terms:c.size,squaredNorm:actual});
  }
  return {row:A.length,distinctUnorderedTripleSums:sums.size,
    allSignedFrequencies:supports.size,observations};
}
console.log(JSON.stringify(run(), null, 2));
