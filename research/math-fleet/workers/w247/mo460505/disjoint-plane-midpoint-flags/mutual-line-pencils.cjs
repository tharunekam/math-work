'use strict';
const assert = require('node:assert/strict');

let pencils = 0;
for (let t=0;t<=13;t++) for (let a=0;a<=13-t;a++) for (let h=0;h<=t;h++) {
  // The second expression in the maximum is twice the mark-capacity
  // bound. The third uses both sides of the ten-line pencil.
  const G = 3*(a*(a-1)+2*a*t+h*(h-1));
  const lowerTwice = Math.max(0, 2*(404-72*t-36*(a+h)), 404-6*t*(t-1)-G);
  assert.ok(3*lowerTwice + 139*a + 79*h >= 1692-188*t);
  pencils++;
}

let windows = 0;
for (let m=0;m<=4;m++) for (let b=0;b<=m;b++) for (let c=0;c<=m-b;c++) {
  const j = b+c>0 ? Math.max(m-2,0) : 0;
  const p2 = 6*(m === 1 && b+c === 0) + 12*(m === 0) +
    6*m*Math.max(m-2,0)-3*j;
  const T = (m-2)*(8*m-12+4*b-2*c);
  const U = (m-2)*(8*m-12+4*b-4*c);
  assert.ok(3*T >= 2*p2-4*c);
  assert.ok(3*U >= 2*p2-15*c);
  windows++;
}
const nCost = 5*94 + (7*139+3*79)/2;
assert.equal(nCost,1075);
const rows=[];
for (let n=0;n<=1463;n++) {
  const demand=235*2926-nCost*n;
  const baseT=8637552+2880*n, baseU=8988672+1920*n;
  const T=4*Math.ceil(Math.max(3*baseT,3*baseT+4*demand-4*240*n)/12);
  const U=Math.ceil(Math.max(3*baseU,3*baseU+4*demand-15*240*n)/3);
  rows.push({noncyclicPlanes:n,orderedTriangles:Math.ceil(T/3),
    unorderedSupportingPairs:Math.max(Math.ceil(T/442),Math.ceil(U/444))});
}
const ordered=Math.min(...rows.map(r=>r.orderedTriangles));
const pairs=Math.min(...rows.map(r=>r.unorderedSupportingPairs));
assert.equal(ordered,3184790);
assert.equal(pairs,22042);
const minimizing=(field,value)=>rows.filter(r=>r[field]===value).map(r=>r.noncyclicPlanes);
console.log(JSON.stringify({pencils,windows,planeMixtures:rows.length,orderedTriangles:ordered,
  unorderedSupportingPairs:pairs,allCyclic:rows[0],allNoncyclic:rows.at(-1),
  minimizingTriangles:minimizing('orderedTriangles',ordered),
  minimizingPairs:minimizing('unorderedSupportingPairs',pairs)},null,2));
