'use strict';
// Run with node verify_cubic_context_free_sidon.js
const directions = [[1,0,0], [1,1,0], [1,5,0], [1,5,1], [1,5,7], [3,5,7]];
function determinant(a, b, c) {
  return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
    + a[2]*(b[0]*c[1]-b[1]*c[0]);
}
function assert(ok, reason) { if (!ok) throw Error(reason); }
const dependent = [];
const spanning = [];
for (let i=0; i<6; ++i) for (let j=i+1; j<6; ++j) for (let k=j+1; k<6; ++k) {
  if (determinant(directions[i], directions[j], directions[k])) {
    spanning.push((1<<i) | (1<<j) | (1<<k));
  } else dependent.push([i+1,j+1,k+1].join(''));
}
assert(dependent.join(',') === '123,156,345', 'dependent triples');
for (let mask=1; mask<63; mask+=2) {
  assert(spanning.some(m => (m & mask) === m || (m & mask) === 0), 'coplanar bipartition');
}
const K = 729n;
const words = [];
for (let x=0; x<=6; ++x) for (let y=0; y<=6; ++y) for (let z=0; z<=6; ++z) {
  const blocks = [2*x,6*z,z,4*y,y,x];
  let value = 0n;
  for (let i=0; i<6; ++i) value = (K*value + 3n**BigInt(5-i)) * K**BigInt(blocks[i]);
  const analytic = directions.reduce((sum, v, i) => sum + 3n**BigInt(i)
    * K**BigInt(i+v[0]*x+v[1]*y+v[2]*z), 0n);
  assert(value === analytic, 'marker exponent');
  words.push(value);
}
const sums = new Set();
for (let i=0; i<words.length; ++i) for (let j=0; j<=i; ++j) {
  const sum = words[i] + words[j];
  assert(!sums.has(sum), 'integer pair collision');
  sums.add(sum);
}
const receipt = {directions: directions.length, dependent, testedBipartitions: 31,
  parameterTriples: words.length, distinctPairSums: sums.size};
console.log(JSON.stringify(receipt));