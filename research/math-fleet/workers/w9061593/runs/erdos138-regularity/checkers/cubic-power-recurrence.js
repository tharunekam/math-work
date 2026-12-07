"use strict";
const fail=(condition,label)=>{if(!condition)throw Error(label)};
const mod=(x,p)=>((x%p)+p)%p;
const pow=(x,k,p)=>{let r=1;for(let i=0;i<k;i++)r=mod(r*x,p);return r};
const norm=(a,p)=>Math.min(mod(a,p),mod(-a,p));
const prime=n=>n>1 && !Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).some(d=>n%d===0);
const primes=Array.from({length:251},(_,i)=>i+1).filter(prime);
let stages=0, pairs=0, nontrivial=0, largest=0, witness=null, diff=0;
for(const p of [...primes,2017,4093]){
  const alphas=p<300?Array.from({length:p-1},(_,i)=>i+1):Array.from({length:127},(_,i)=>1+(i*769)%(p-1));
  for(const a of alphas){
    const values=Array.from({length:p},(_,i)=>norm(a*pow(i+1,3,p),p));
    for(const q of [2,3,4,6,8,10,12,16,20,24,32].filter(q=>2*q<=p)){
      const idx=values.findIndex(v=>v*q<=p);
      fail(idx>=0,"missing exact cubic hit");const r=idx+1;
      const exact=BigInt(a)*BigInt(r)**3n, P=BigInt(p), z=(exact+P/2n)/P;
      const signed=exact-z*P, d=signed<0?-signed:signed;
      fail(d*BigInt(q)<=P && r<=p && BigInt(r)<=BigInt(q)**105n,"bad natural witness");
      stages++;if(r<p)nontrivial++;if(r>largest){largest=r;witness={p,a,q,r,z:z.toString(),errorNumerator:d.toString()}}
    }
    pairs++;
  }
  for(let h=1;h<=Math.min(7,p-1);h++)for(let d=1;d<=Math.min(7,p-1);d++)for(let e=1;e<=Math.min(7,p-1);e++){
    for(let n=0;n<Math.min(p,24);n++){
      const lhs=mod(h*(pow(n+d+e,3,p)-pow(n+e,3,p)-pow(n+d,3,p)+pow(n,3,p)),p);
      fail(lhs===mod((6*n+3*(d+e))*h*d*e,p),"second difference");diff++;
    }
  }
}
let counts=0;
for(const p of [5,7,11,13,17,19])for(let h=1;h<p;h++)for(let d=1;d<p;d++)for(let e=1;e<p;e++){
  const slope=mod(6*h*d*e,p),c=mod(3*h*d*e*(d+e),p);
  const cube=[],linear=[];for(let n=1;n<=p;n++){cube.push(mod(h*(pow(n+d+e,3,p)-pow(n+d,3,p)-pow(n+e,3,p)+pow(n,3,p))-c,p));linear.push(mod(n*slope,p))}
  const bins=new Int16Array(p),hist=new Int16Array(p);for(let i=0;i<p;i++){
    bins[cube[i]]++;hist[linear[i]]++;
    fail(bins.every((v,j)=>v===hist[j]),"every truncated sum of complex roots in the same cyclic group ring");counts++;
  }
}
console.log(JSON.stringify({rationalCubicRecurrence:{primes:[...primes,2017,4093].length,phases:pairs,phasePrecisionPairs:stages,nonzeroResidueWitnesses:nontrivial,largestFirstWitness:largest,example:witness},exactSecondCubicDifferences:diff,allTruncatedGroupRingIdentities:counts},null,2));
