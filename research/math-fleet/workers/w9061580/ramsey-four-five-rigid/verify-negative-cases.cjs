'use strict';
const core = require('./verify-minimum-deficit.cjs');
const single = require('./verify-indexed-edge.cjs');
const double = require('./verify-codegree-two.cjs');
const {fastFramesTwo} = require('./verify-indexed-codegree-two.cjs');

const [A,B] = core.inputs();
const D = core.catalogData(A,B);
const cases = [];
for (let a=0; a<A.length; a++) {
  for (let b=0; b<B.length; b++) {
    if (2*D.tb[b]-30-core.variance(A[a]) === -2) cases.push([a,b]);
  }
}
if (cases.length!==351) throw new Error('Unexpected pointed catalogue size');
const first = Number(process.argv[2] ?? 0);
const end = Number(process.argv[3] ?? cases.length);
if (!Number.isInteger(first) || !Number.isInteger(end) || first<0 || first>end || end>cases.length) throw new Error('Use a half-open subrange of 0..351');
let oldA=-1, oneIndex=null, twoIndex=null;
for (let id=first; id<end; id++) {
  const [a,b] = cases[id];
  let result;
  if (A[a].some(m=>core.count(m)===1)) {
    if (a!==oldA) oneIndex=single.frameIndex(single.geometryIndex(A,B,D,a));
    result=single.fastOne(A,B,D,oneIndex,a,b);
  } else {
    if (!A[a].some(m=>core.count(m)===2)) throw new Error('No eligible marked neighbor');
    if (!twoIndex) twoIndex=double.sideIndex(B,D,2);
    const P=core.prepare(A[a],B[b],D), solver=double.frameSearchTwo(P);
    const geometry=fastFramesTwo(P,B,D,twoIndex,solver.accept);
    result={root:[a,b],D:-2,geometry,search:solver.out};
  }
  if (result.search.solutions!==0) throw new Error('A physical witness must be inspected at '+a+','+b);
  console.log(JSON.stringify({id,...result}));
  oldA=a;
}
