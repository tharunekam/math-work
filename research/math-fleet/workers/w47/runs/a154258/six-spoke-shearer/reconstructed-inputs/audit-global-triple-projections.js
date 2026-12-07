"use strict";
const fs=require("node:fs");
function auditProjection(z){
  const [a,b,c]=z.support,D=a*b*c,p=BigInt(z.prime);
  const mod=t=>(t%p+p)%p,seq=[];
  const fib=[0n,1n];for(let i=2;i<=12;i++)fib.push(fib[i-1]+fib[i-2]);
  for(let j=0;j<6;j++){const v=[fib[j],fib[j+6]];
    for(let k=2;k<D;k++)v.push(mod(18n*v[k-1]-v[k-2]));
    seq.push(v);
  }
  const square=seq.map(v=>v.map(x=>x*x%p)),maxTriplet=[];
  function multiset(v){const m=new Map();for(const x of v)m.set(x,(m.get(x)||0)+1);return m}
  for(let j=0;j<6;j++){
    const info=z.phases[j],rep=info.representative;
    if(rep>j||!Number.isInteger(rep)||!z.representatives.includes(rep))throw Error("invalid source phase");
    if(rep!==j){
      const target=multiset(square[j]),shift=BigInt(info.shift);
      for(const t of square[rep]){const y=mod(t+shift),old=target.get(y);if(!old)throw Error("missing translation");target.set(y,old-1)}
      if([...target.values()].some(n=>n!==0))throw Error("translation cardinality");
      if(JSON.stringify(info.bounds)!==JSON.stringify(maxTriplet[rep]))throw Error("wrong inherited bound");
      maxTriplet.push(info.bounds);continue;
    }
    const hist=z.moduli.map(M=>[new Uint32Array(M),new Uint32Array(M)]),Ms=z.moduli.map(BigInt);
    for(let h=0;h<2;h++){
      const primary=seq[2+2*h];
      for(const x of primary)for(const y of square[j]){
        const res=mod(x+y);
        for(let m=0;m<Ms.length;m++)hist[m][h][Number(res%Ms[m])]++;
      }
    }
    const stats=hist.map(([A,B],m)=>{let l=0,r=0,sum=0;
      for(let k=0;k<A.length;k++){if(A[k]>l)l=A[k];if(B[k]>r)r=B[k];if(A[k]+B[k]>sum)sum=A[k]+B[k]}
      return [z.moduli[m],l,r,sum]});
    if(JSON.stringify(stats)!==JSON.stringify(info.summaries))throw Error("unweighted enumeration disagrees with grouped calculation");
    const bounds=[1,2,3].map(k=>Math.min(...stats.map(s=>s[k])));
    if(JSON.stringify(bounds)!==JSON.stringify(info.bounds))throw Error("bucket maximum mismatch");
    maxTriplet.push(bounds);
  }
  return {prime:z.prime,ordered_pairs_checked:2*D*D*z.representatives.length,phases:6};
}
module.exports={auditProjection};
if(require.main===module){
 let evaluated=0,examined=0;for(const file of process.argv.slice(2))for(const z of JSON.parse(fs.readFileSync(file,"utf8"))){const r=auditProjection(z);evaluated++;examined+=r.ordered_pairs_checked;console.log(JSON.stringify(r))}
 console.log(JSON.stringify({primes:evaluated,ordered_pairs_checked:examined}));
}
