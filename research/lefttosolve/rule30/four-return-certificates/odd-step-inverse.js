'use strict';

function weight(mask) {
  let size=0;
  while (mask) {mask &= mask-1; ++size;}
  return size;
}

function allowsNoOddTriple(mask, period) {
  for (let start=0; start<period; ++start) {
    if (!((mask >>> start) & 1)) continue;
    for (let step=1; step<period; step+=2) {
      const y=(start+step)%period, z=(start+2*step)%period;
      if (((mask >>> y) & 1) && ((mask >>> z) & 1)) return false;
    }
  }
  return true;
}

function replay() {
  const models=[];
  for (let mask=0; mask<256; ++mask) {
    if (weight(mask)===4 && allowsNoOddTriple(mask,8)) models.push(mask);
  }
  if (models.length!==14) throw Error('Unexpected number of extremal models');
  const lifts=models.map(x=>x|(x<<8));
  let total=0, largestOutside=0, outsideAtLargest=0, above=0;
  for (let mask=0; mask<65536; ++mask) {
    if (!allowsNoOddTriple(mask,16)) continue;
    ++total;
    const card=weight(mask), alternatives=lifts.filter(x=>(mask&~x)===0).length;
    if (card>6) {
      ++above;
      if (alternatives!==1) throw Error('The containing model is not unique');
    }
    if (!alternatives) {
      if (card>largestOutside) {largestOutside=card; outsideAtLargest=0;}
      if (card===largestOutside) ++outsideAtLargest;
    }
  }
  const sharp=[0,1,3,5,7,8], witness=sharp.reduce((a,i)=>a|(1<<i),0);
  if (largestOutside!==6 || !allowsNoOddTriple(witness,16) || lifts.some(x=>(witness&~x)===0)) {
    throw Error('The sharpness witness failed');
  }
  return {periodEightModels:models, period16:{allMasks:65536,zeroTripleMasks:total,
    qualifyingAboveThreeEighths:above, largestSizeOutsideAllModels:largestOutside,
    maximizersOutsideAllModels:outsideAtLargest,explicitSharpnessWitness:sharp}};
}

module.exports={replay};
if (require.main===module) {
  require('node:assert/strict').deepEqual(replay(),require('./odd-step-inverse-receipt.json'));
  console.log('Verified all fourteen models, uniqueness through period sixteen, and the sharp counterexample.');
}
