'use strict';
const assert = require('node:assert/strict');
function ceil(a,b) {return Math.floor((a+b-1)/b);}

// A rooted local line has ten disjoint neighboring lines. List the
// multiplicities of the values u = (# type B neighbors) + (# type C).
const models = [[[1,13],[7,13]], [[1,1],[4,7],[7,15],[10,3]]];
const profile = models.map(rows => ({
  high:rows.reduce((s,[u,c])=>s+(u>=7?c:0),0),
  excess:rows.reduce((s,[u,c])=>s+c*(u-(u>=7?7:1)),0)
}));
assert.deepEqual(profile,[{high:13,excess:0},{high:18,excess:30}]);
for(let t=0;t<=13;t++)
  assert.ok(202*(6-t)*(13-t)<=39*Math.max(404-72*t,0));
const noncyclicCost=101*108*(18-13)+(101*24+117*12)*30;
assert.equal(noncyclicCost,169380);
for (let m=0;m<=4;m++) for(let b=0;b<=m;b++) for(let c=0;c<=m-b;c++) {
  const penalty = m===0?436:m===1&&b+c===0?319:m===3?202:m===4?606:0;
  const T=(m-2)*(8*m-12+4*b-2*c);
  const U=(m-2)*(8*m-12+4*b-4*c);
  assert.ok(319*T>=4*penalty+(m===0||m===3?1106:0));
  assert.ok(319*U>=4*penalty-(m===3&&c===3?808:0));
}
const points=133, lines=points*132/6, maxNoncyclic=1463;
const K=17170*lines;
const rows=[];
for(let n=0;n<=maxNoncyclic;n++) {
  const basicT=8637552+2880*n;
  const enhancedT=ceil(319*basicT+4*(K-noncyclicCost*n)+1106,319);
  // The full T count is divisible by four by the marked three-line count.
  const T=4*ceil(Math.max(basicT,enhancedT),4);
  const basicU=8988672+1920*n;
  const U=Math.max(basicU,ceil(319*basicU+4*(K-noncyclicCost*n)-808*80*n,319));
  rows.push({n,orderedTriangleLowerBound:ceil(T,3),
    unorderedSupportingPairLowerBound:Math.max(ceil(T,442),ceil(U,444))});
}
const N=Math.min(...rows.map(r=>r.orderedTriangleLowerBound));
const D=Math.min(...rows.map(r=>r.unorderedSupportingPairLowerBound));
assert.equal(N,3089174);assert.equal(D,21421);
console.log(JSON.stringify({checkedNumbersOfNoncyclicPlanes:rows.length,rootedDisjointNeighborModels:profile,
  mixedProfileCost:noncyclicCost,orderedReflectedTriangleLowerBound:N,unorderedSupportingPairLowerBound:D,
  minimumFlagCases:rows.filter(r=>r.orderedTriangleLowerBound===N).map(r=>r.n),
  minimumSupportingCases:rows.filter(r=>r.unorderedSupportingPairLowerBound===D).map(r=>r.n),
  allCyclic:rows[0],allNoncyclic:rows[maxNoncyclic]},null,2));
