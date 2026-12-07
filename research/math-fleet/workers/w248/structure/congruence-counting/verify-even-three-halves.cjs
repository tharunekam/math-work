'use strict';
const {frame,check}=require('./euclidean-translation-certificates.cjs');
const {direct}=require('./literal-even-terminal-incidence.cjs');
const candidateFrames=[[9,-7],[7,-2],[16,-13],[7,-6],[7,-5],[7,-4],[5,2],[5,-3],[5,-4],[5,-2],[8,-7],[8,-5]];
function verify(){
 const small=require('./even-terminal-incidence-small.json');for(const z of small){if(JSON.stringify(direct(z.n))!==JSON.stringify(z)||z.excess<0)throw Error('finite signed comparison');}
 if(small.length!==25||small.some((v,i)=>v.n!==4+2*i))throw Error('small coverage');
 const counts=Array(candidateFrames.length).fill(0);
 for(let n=54;n<=1340;n+=2){let witnessed=false;
  for(const [i,[z,x]] of candidateFrames.entries()){
   const f=frame(n,z,x);if(!f)continue;const e=(f.b%n+n)%n,b=Math.min(e,n-e);
   if(b<f.cost)continue;const k=Math.ceil((b+f.cost)/2);if(k>=n/2)continue;
   const sign=e===b?1:-1;let tail=((sign*k-e)%n+n)%n;if(2*tail>n)tail-=n;
   const cost=f.cost+Math.abs(tail);if(cost>k)throw Error('frame cost');
   check(n,sign*k,z,x,tail,cost);witnessed=true;counts[i]++;break;
  }
  if(!witnessed)throw Error('missing split cutoff '+n);
 }
 return {directEvenLevels:small.length,nonwrapEvenLevels:counts.reduce((a,b)=>a+b,0),frameUses:counts};
}if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};
