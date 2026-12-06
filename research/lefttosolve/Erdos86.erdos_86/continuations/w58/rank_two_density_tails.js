'use strict';
const assert = require('node:assert/strict');
function rank(rows) {
  const basis = new Map();
  for (let v of rows) while (v !== 0n) {
    const bit = v & -v;
    if (!basis.has(bit)) { basis.set(bit, v); break; }
    v ^= basis.get(bit);
  }
  return basis.size;
}
const bit = (x, i) => Number((x >> BigInt(i)) & 1n);
const mask = (xs) => xs.reduce((v, x, i) => v | (BigInt(x) << BigInt(i)), 0n);
function parity(x) {
  let y=0; while(x) { y^=1; x&=x-1n; } return y;
}
function foolingRows(R) {
  const n=R*(R-1)+1, f=[1,...Array(R-1).fill(0)];
  for(let d=R;d<n;d++) f.push(f[d-R]^f[d-R+1]);
  return Array.from({length:n},(_,i)=>mask(Array.from({length:n},(_,j)=>1-f[(n+i-j)%n])));
}
function audit(rows) {
  let pairs=0,quarters=0,halves=0;
  for(let i=0;i<rows.length;i++) {
    assert.ok(rows[i].every(v=>bit(v,i)===0));
    const r=rank(rows[i]); assert.ok(r===1||r===2);
    if(r===1) halves++; else quarters++;
    for(let j=i+1;j<rows.length;j++) {
      assert.ok(rows[i].some(v=>bit(v,j))||rows[j].some(v=>bit(v,i)));
      pairs++;
    }
  }
  return {axes:rows.length,quarters,halves,pairs};
}
function fast(nThin) {
  const f=foolingRows(3),n=f.length, g=1n<<BigInt(n);
  const rows=f.map((v,i)=>i<nThin?[v,g]:[v]);
  rows.push([g-1n]); const report=audit(rows),D=rank(rows.flat());
  assert.ok(D<=6);
  let edgesTwice=0,full=0;
  for(let x=0n;x<2n*g;x++) {
    const d=rows.filter(u=>u.every(v=>parity(v&x)===0)).length;
    edgesTwice+=d; full+=+(d===rows.length);
  }
  assert.equal(4*edgesTwice,Number(2n*g)*(2*report.halves+report.quarters));
  assert.equal(full,Number(2n*g)/(2**D));
  return {...report,nThin,fullDegreeCodimension:D,fullDegreeVertices:full};
}
function slow(extra) {
  const R=3,f=foolingRows(R),N=f.length,a=N*N;
  const cells=Array.from({length:a},(_,i)=>[Math.floor(i/N),i%N]);
  const rows=cells.map(x=>[0,1].map(h=>mask(cells.map(y=>bit(f[x[h]],y[h])))));
  const tensorRank=rank(rows.flat()); assert.equal(tensorRank,7);
  for(let j=0;j<extra;j++) rows.push([(1n<<BigInt(a+j))-1n]);
  const report=audit(rows),relative=rows.slice(a+1).map(u=>u[0]>>BigInt(a));
  assert.equal(report.quarters,a); assert.equal(report.halves,extra);
  assert.equal(rank(relative),Math.max(0,extra-1));
  return {...report,tensorRank,independentFillerAfterFirst:rank(relative)};
}
const fastSeeds=Array.from({length:8},(_,i)=>fast(i));
const slowSeeds=[0,1,7,24,49,98].map(slow);
process.stdout.write(JSON.stringify({fastSeeds,slowSeeds},null,2)+'\n');
