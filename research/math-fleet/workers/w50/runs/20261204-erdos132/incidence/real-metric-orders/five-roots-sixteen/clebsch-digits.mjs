import assert from 'node:assert/strict';

// Represent F16 as F2[X]/(X^4 + X + 1). The powers of X partition F16*.
const powers = [1];
for (let j = 1; j < 15; ++j) {
  let x = powers[j-1] << 1;
  if (x & 16) x ^= 19;
  powers.push(x);
}
assert.equal(new Set(powers).size, 15);
const cosets = [0,1,2].map(h => powers.filter((_,j) => j % 3 === h));
const count = new Uint8Array(65536);
for (let m=1; m<count.length; ++m) count[m]=count[m>>1]+(m&1);
const neighbors = cosets.map(H => Array.from({length:16}, (_,x) =>
  H.reduce((mask,h) => mask | (1 << (x ^ h)), 0)));
const edges = neighbors.map(neigh => {
  const result = new Uint8Array(65536);
  for (let m=1; m<result.length; ++m) {
    const rest=m & (m-1), i=31-Math.clz32(m ^ rest);
    result[m]=result[rest]+count[neigh[i]&rest];
  }
  return result;
});

export { count, cosets, neighbors, edges };

export function multiply(x,y) {
  let result=0;
  while (y) {
    if (y&1) result^=x;
    x<<=1;
    if (x&16) x^=19;
    y>>=1;
  }
  return result;
}
export function power(x,n) {
  let result=1;
  while (n) {
    if (n&1) result=multiply(result,x);
    x=multiply(x,x);
    n>>=1;
  }
  return result;
}
export function projection(delta,axis) {
  const value=multiply(delta,power(axis,4));
  return value^power(value,4);
}
