'use strict';

// Finite product laws with history-dependent predictors. In component ell, each
// selected block consists of a weighted code and a bit whose conditional value
// depends on that code. Seeds couple all conditional block distributions.
function verify(r, q, radius, components) {
  const size = q ** r;
  const seeds = 2 ** (r + 1);
  const cellCapDenominator = size;
  const mixWeights = Array.from({length:components}, (_,i) => i+1);
  const weightTotal = mixWeights.reduce((s,x)=>s+x,0);
  const weights = Array.from({length:q}, (_,i)=>1+(i%3));
  const codeWeight = weights.reduce((s,x)=>s+x,0);
  const denominator = BigInt(seeds * codeWeight**r * weightTotal);
  const M = BigInt(cellCapDenominator), terms = Array(size).fill(0n);
  const maxChildren = 2*radius+1;
  let largestAbsoluteTree = 0, events = 0;
  for (let ell=0;ell<components;ell++) {
    const alphaCounts = Array(size).fill(0);
    const codeWeights = Array(size).fill(0);
    for (let seed=0;seed<seeds;seed++) {
      let tree = 0;
      for (let idx=0;idx<size;idx++) {
        let state = 3*ell+(seed%2), tmp=idx, ok=true, codeMass=1;
        for (let j=0;j<r;j++) {
          const t=tmp%q; tmp=Math.floor(tmp/q);
          const guess=(state*3+j+ell)%q;
          if (Math.abs(t-guess)>radius) ok=false;
          codeMass*=weights[(t+ell+j)%q];
          const auxiliary=(Math.floor(seed/2**(j+1))%2) ^ ((t+ell+j)%2);
          state=(state*5 + 3*t + auxiliary+ell) % (q*3+1);
        }
        codeWeights[idx]=codeMass;
        if (ok) {alphaCounts[idx]++;tree++;events++;}
      }
      if(tree>maxChildren**r) throw Error('conditional predictor tree');
      largestAbsoluteTree=Math.max(largestAbsoluteTree,tree);
    }
    if(alphaCounts.reduce((s,x)=>s+x,0)>seeds*maxChildren**r) throw Error('alpha total');
    if(codeWeights.reduce((s,x)=>s+x,0)!==codeWeight**r) throw Error('product normalization');
    for(let j=0;j<size;j++) terms[j]+=BigInt(mixWeights[ell]*codeWeights[j]*alphaCounts[j]);
  }
  let capped=0n;
  for(const u of terms) capped+=u*M<denominator?u*M:denominator;
  // The overlap at cap 1/M is capped/(M*denominator).
  // Its square is at most components*(2*radius+1)^r/M.
  if(capped**2n>BigInt(components*maxChildren**r)*M*denominator**2n)throw Error('mixture overlap');
  return {bands:r,codes:q,radius,components,codeVectors:size,seedAssignments:seeds,matchedEvents:events,largestAbsoluteTree,cappedOverlapNumerator:String(capped),cappedOverlapDenominator:String(M*denominator)};
}

function run() {
  const result=[];
  for(const r of [1,2,3,4]) for(const q of [3,5,7]) for(const radius of [0,1]) for(const k of [1,3]) result.push(verify(r,q,radius,k));
  return result;
}
if (require.main===module) console.log(JSON.stringify(run(),null,2));
module.exports={verify,run};
