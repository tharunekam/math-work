'use strict';
const assert = require('node:assert/strict');

const V = Array.from({length: 17}, (_, i) => i);
const Q = new Set([1,2,4,8,9,13,15,16]);
const W = V.slice(0,7);
const Wc = V.slice(7);
const A = V.map(i => V.reduce((bits,j) =>
  bits | (Number(Q.has((j-i+17)%17)) << j), 0));
const bit = (m,i) => (m >> i) & 1;
function pop(m) {
  let count = 0;
  for (; m; m &= m-1) count++;
  return count;
}
function subsets(X,s) {
  if (s === 0) return [[]];
  return X.flatMap((x,i) => subsets(X.slice(i+1),s-1).map(V => [x,...V]));
}
function rref(input,n) {
  const rows = input.slice(), pivots = [];
  for (let j = 0; j < n; j++) {
    const h = pivots.length, b = 1n << BigInt(j);
    const pivot = rows.findIndex((v,i) => i >= h && (v & b) !== 0n);
    if (pivot < 0) continue;
    [rows[h],rows[pivot]] = [rows[pivot],rows[h]];
    for (let i = 0; i < rows.length; i++)
      if (i !== h && (rows[i] & b) !== 0n) rows[i] ^= rows[h];
    pivots.push(j);
  }
  const kernel = [];
  for (let j = 0; j < n; j++) if (!pivots.includes(j)) {
    let v = 1n << BigInt(j);
    pivots.forEach((p,i) => {
      if (rows[i] & (1n << BigInt(j))) v |= 1n << BigInt(p);
    });
    kernel.push(v);
  }
  return {rank:pivots.length,kernel};
}
function binaryRank(rows) {
  const pivots = new Map();
  for (let row of rows) while (row) {
    const low = row & -row, p = pivots.get(low);
    if (p === undefined) { pivots.set(low,row); break; }
    row ^= p;
  }
  return pivots.size;
}

const corners = Array.from({length:128},(_,i) => i);
const mid = corners.filter(m => pop(m) === 4);
const blocks = [];
let zeroValues = 0;
for (const I of subsets(Wc.slice(0,-1),5)) {
  const rows = W.concat(I);
  const J = Wc.filter(i => !I.includes(i));
  const cmask = W.concat(J).reduce((m,i) => m | (1 << i),0);
  const values = corners.map(m => {
    const submatrix = rows.map(i => (A[i] ^ (m & (1 << i))) & cmask);
    return Number(binaryRank(submatrix) === 12);
  });
  for (const x of corners) if (pop(x) !== 4) {
    assert.equal(values[x],0); zeroValues++;
  }
  blocks.push(mid.reduce((row,x,j) => row | (BigInt(values[x]) << BigInt(j)),0n));
}
assert.equal(blocks.length,126);
const result = rref(blocks,35);
assert.equal(result.rank,34);
const word = mid.filter((_,j) => result.kernel[0] & (1n << BigInt(j)));
assert.deepEqual(word,[29,43,45,83,90,92,101,106]);

const layerSizes = [...new Set(Array.from({length:8},(_,h) =>
  Array.from({length:h+1},(_,s) => subsets(W.slice(0,h),s).length)).flat())].sort((a,b) => a-b);
assert.equal(layerSizes.includes(8),false);
const projections = [];
for (const root of [0,1]) {
  const base = A.map((row,i) => row ^ (root << i));
  const {rank,kernel} = rref(base.map(BigInt),17);
  assert.equal(rank,root ? 9 : 8);
  const rows = V.map(i => kernel.reduce((row,w,j) =>
    row | (Number((w >> BigInt(i)) & 1n) << j),0));
  const radius = root ? 2 : 3;
  for (let s = 1; s <= (root ? 4 : 7); s++) {
    const counts = {};
    for (const sites of subsets(V,s)) {
      const k = binaryRank(sites.map(i => rows[i]));
      counts[k] = (counts[k] || 0) + 1;
    }
    const kmin = Math.min(...Object.keys(counts).map(Number));
    if (s <= radius) assert.equal(kmin,s);
    else assert.ok(rank + 2*kmin - s >= 12);
    projections.push({root,size:s,minimum:kmin,counts});
  }
}
const binarySpectrum = [0,0,0,0];
for (let mask = 0; mask < 1 << V.length; mask++) {
  const rank = binaryRank(A.map((row,i) => row ^ (mask & (1 << i))));
  const s = pop(mask), expected = s <= 3 ? 8+s : s >= 15 ? 9+17-s : null;
  if (expected === null) assert.ok(rank > 11);
  else { assert.equal(rank,expected); binarySpectrum[rank-8]++; }
}
assert.deepEqual(binarySpectrum,[1,18,153,816]);
console.log(JSON.stringify({field:'binary prime subfield',
  window:W,determinants:blocks.length,booleanCorners:128,checkedZeroValues:zeroValues,
  middleCorners:mid.length,rank:result.rank,kernelSupport:word,
  possibleNonemptyProductLayerSizes:layerSizes,projectionRankHistograms:projections,
  exhaustiveBinaryRanks8Through11:binarySpectrum},null,2));
