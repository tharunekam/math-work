'use strict';
function insist(x,m){if(!x)throw Error(m);}
const mod=(x,p)=>((x%p)+p)%p;
const plus=(x,y)=>[x[0]+y[0],x[1]+y[1]],minus=(x,y)=>[x[0]-y[0],x[1]-y[1]];
const sq=([a,b])=>[a*a+5*b*b,2*a*b];
function sign([a,b]){if(!b)return Math.sign(a);if(!a)return Math.sign(b);if(Math.sign(a)===Math.sign(b))return Math.sign(a);return Math.sign(a)*(Math.sign(a*a-5*b*b));}
function fourCos(p,k){
  const z=mod(k,p);if(!z)return [4,0];
  if(p===2)return [-4,0];if(p===3)return [-2,0];
  if(p===5)return z===1||z===4?[-1,1]:[-1,-1];throw Error('nonquadratic');
}
function frequencyWeights(S,p){
 return Array.from({length:p},(_,k)=>{
   let c=[0,0];for(const a of S)for(const b of S)c=plus(c,fourCos(p,(a-b)*k));return sq(c);
 });
}
let dictionaryChecks=0,certifiedShifts=0,physicalCounts=0,genuineOmittedNonzero=0,zeroOnly=0;
for(const p of [2,3,5])for(let dom=1;dom<2**p;dom++){
  const S=Array.from({length:p},(_,i)=>i).filter(i=>dom>>i&1),W=frequencyWeights(S,p);
  const R=Array(p).fill(0);for(const a of S)for(const b of S)for(const c of S)for(const d of S)R[mod(a+b-c-d,p)]++;
  for(let mask=1;mask<2**p;mask+=2){
    dictionaryChecks++;let tail=[0,0];for(let k=0;k<p;k++)if(!(mask>>k&1))tail=plus(tail,W[k]);
    if(sign(minus([16*S.length**4,0],tail))<=0)continue;
    for(let t=0;t<p;t++){
      let phases=true;for(let k=0;k<p;k++)if((mask>>k&1)&&sign(fourCos(p,t*k))<0)phases=false;
      if(!phases)continue;
      insist(R[t]>0,'proved missing support');certifiedShifts++;
      if(t&&mask!==2**p-1&&tail.some(z=>z!==0))genuineOmittedNonzero++;
      if(mask===1)zeroOnly++;
    }
  }
}
let domains=0,identities=0,allObserved=0;
function exactExpansion(S,p){
  const diffs=new Array(p).fill(0);for(const a of S)for(const b of S)diffs[mod(a-b,p)]++;
  const R=Array(p).fill(0);for(let i=0;i<p;i++)for(let j=0;j<p;j++)R[mod(i+j,p)]+=diffs[i]*diffs[j];
  const W=[];
  for(let k=0;k<p;k++){
    const spec=Array(p).fill(0),forth=Array(p).fill(0);
    for(let j=0;j<p;j++)spec[mod(j*k,p)]+=diffs[j];
    for(let i=0;i<p;i++)for(let j=0;j<p;j++)forth[mod(i+j,p)]+=spec[i]*spec[j];
    W.push(forth);
  }
  for(let t=0;t<p;t++){
    const out=Array(p).fill(0);for(let k=0;k<p;k++)for(let i=0;i<p;i++)out[mod(i+k*t,p)]+=W[k][i];
    const last=out[p-1];for(let i=1;i<p;i++)insist(out[i]===last,'cyclotomic nonconstant coefficient');
    insist(out[0]-last===p*R[t],'exact four-difference Fourier inversion');identities++;if(R[t])allObserved++;
  }
  domains++;
}
for(const p of [2,3,5,7,11])for(let dom=1;dom<2**p;dom++)exactExpansion(Array.from({length:p},(_,i)=>i).filter(i=>dom>>i&1),p);
for(const p of [13,17,19,23,29,31]){
  for(let v=0;v<47;v++){
    const S=Array.from({length:p},(_,x)=>x).filter(x=>(x*x+3*v*x+17)%(p+3)<p/2);
    if(S.length)exactExpansion(S,p);
  }
}
console.log(JSON.stringify({exactFourthMassDictionaryComparison:{fields:[2,3,5],field:'rational pairs representing a+b sqrt(5)',dictionaries:dictionaryChecks,positiveQuadrupleWitnesses:certifiedShifts,nonzeroShiftsWithNonzeroDiscardedMass:genuineOmittedNonzero,certifiedUsingOnlyTrivialCharacter:zeroOnly},exactCyclotomicFourierInversion:{completeDomainsThrough:11,largestTestedPrime:31,wholeDomains:domains,directions:identities,representedDirections:allObserved}},null,2));
