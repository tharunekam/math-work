"use strict";
const factors={...require("../inverse-700/components.json"),...require("../inverse-700-completion/components.json")};
const limit=700;
function smallestPrime(n){
  for(let p=2;p*p<=n;p++)if(n%p===0)return p;
  return n;
}
function eligible(e,d){
  return factors[e].map(BigInt).filter(q=>q%24n===1n&&BigInt(d)%q!==0n);
}
function fullOrderSieve(){
  const survivors=[],counts={tested:0,excluded:0,maximumStates:0};
  for(let d=5;d<=limit*limit;d+=2){
    if(d%3===0)continue;
    const l=smallestPrime(d);if(l===d||d/l>limit)continue;
    counts.tested++;
    const s=new Set([1]),mod=BigInt(d);
    for(let e=1;e<=d/l;e++){
      if(d%e)continue;
      for(const q of eligible(e,d)){
        const t=Number(q%mod);for(const u of [...s])s.add((u*t)%d);
      }
    }
    counts.maximumStates=Math.max(counts.maximumStates,s.size);
    if(s.has((d+1)/2))survivors.push(d);else counts.excluded++;
  }
  return {...counts,survivors};
}
function primeCofactorSieve(bound=1000000){
  const sieve=new Uint8Array(bound+1),primes=[];
  for(let p=2;p<=bound;p++)if(!sieve[p]){
    if(p>=5)primes.push(p);
    for(let a=p*p;a<=bound;a+=p)sieve[a]=1;
  }
  const rows=[];
  for(let m=1;m<=limit;m+=2){
    if(m%3===0)continue;
    let divisors=new Set([1n]);
    for(let e=1;e<=m;e++)if(m%e===0)for(const q of eligible(e,m)){
      for(const d of [...divisors])divisors.add(d*q);
    }
    const restrictions=[...divisors].filter(d=>d>1n).map(d=>2n*d-1n);
    const allowable=primes.filter(p=>m%p&&restrictions.some(z=>z%BigInt(p)===0n));
    rows.push({m,divisors:divisors.size,ceiling:String(restrictions.reduce((a,b)=>a>b?a:b,1n)),primes:allowable});
  }
  const byM=new Map(rows.map(r=>[r.m,r.primes]));
  const twice=[];
  for(const p of primes){if(p>limit)break;for(let P=p;P<=limit;P*=p){
    for(const q of byM.get(P)){if(q<=p||q>limit)continue;for(let Q=q;Q<=limit;Q*=q){
      if(byM.get(Q).includes(p))twice.push([p,P,q,Q,P*Q]);
    }}
  }}
  return {bound,rows,twice};
}
module.exports={fullOrderSieve,primeCofactorSieve};
if(require.main===module){
 const {certifiedOrders}=require("../inverse-certified/extended/replay").run();
 if(certifiedOrders!==limit)throw Error("primality prerequisite");
 console.log(JSON.stringify({full:fullOrderSieve(),complement:primeCofactorSieve()},null,2));
}
