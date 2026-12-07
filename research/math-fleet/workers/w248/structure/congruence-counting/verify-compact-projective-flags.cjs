'use strict';
const {torusDistancesCompact}=require('./compact-projective-flag-distance.cjs'),{torusDistances}=require('./torus-and-antidiagonal-distances.cjs');
function verify(){
 const cases=[[3,4],[4,6],[5,8],[7,8],[12,10],[15,12],[24,14],[37,18],[60,22],[96,25],[131,28],[180,31],[255,33],[514,35],[682,36]];
 return cases.map(([n,cap])=>{const a=torusDistancesCompact(n,cap),b=torusDistances(n,cap);if(JSON.stringify(a)!==JSON.stringify(b))throw Error('two-flag traversal '+n);
  return [n,cap,a.equalTests,a.swapTests];});
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};
