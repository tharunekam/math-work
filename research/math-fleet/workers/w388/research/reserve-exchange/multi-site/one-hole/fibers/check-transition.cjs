"use strict";
const entropy = probabilities => probabilities.reduce((s,p)=>p>0?s-p*Math.log(p):s,0);
const binary = p => entropy([p,1-p]);
function wheel(primes) {
  const P=primes.reduce((a,b)=>a*b,1), unit=new Uint8Array(P);unit.fill(1);
  for(const p of primes)for(let j=0;j<P;j+=p)unit[j]=0;
  return unit;
}
function distribution(primes,H,y,k) {
  const old=primes.filter(p=>p<=y), late=primes.filter(p=>p>y);
  const full=wheel(primes), early=wheel(old), P=full.length, Q=early.length;
  const V=old.reduce((v,p)=>v*(1-1/p),1);
  const delta=1-late.reduce((v,p)=>v*(1-1/p),1);
  if(late[0]<Math.ceil(H/late[0]))throw Error("quotient exceeds late prime");
  const freq=new Map();
  const result=late.map(p=>({p,trueMisses:0,falseList:0,logList:0,counts:new Map()}));
  for(let t=0;t<P;t++) {
    const U=[],out=[];let word=0n;
    for(let n=0;n<H;n++){
      if(early[(t+n)%Q])U.push(n);
      if(full[(t+n)%P]){out.push(n);word|=1n<<BigInt(n);}
    }
    const key=word.toString();
    freq.set(key,(freq.get(key)||0)+1);
    const known=(t%Q)+":"+key;
    for(const r of result){
      const p=r.p,truth=(p-t%p)%p,count=new Uint16Array(p),used=new Uint8Array(p);
      for(const n of U)count[n%p]++;
      for(const n of out)used[n%p]=1;
      let total=0;
      for(let a=0;a<p;a++)if(count[a]>=k&&!used[a])total++;
      const fail=count[truth]<k;
      r.trueMisses+=fail;r.falseList+=total-Number(!fail);
      r.logList+=Math.log(Math.max(1,total));
      if(!r.counts.has(known))r.counts.set(known,new Uint32Array(p));
      r.counts.get(known)[truth]++;
    }
  }
  const Hout=entropy([...freq.values()].map(x=>x/P));
  const upper=Math.min(Math.log(P),Math.log(Q)+H*V*binary(delta));
  let lower=0;
  const checks=result.map(r=>{
    let Hrow=0;
    for(const hist of r.counts.values()){
      const nn=hist.reduce((a,b)=>a+b);
      Hrow+=(nn/P)*entropy([...hist].map(i=>i/nn));
    }
    const p=r.p, fail=r.trueMisses/P, falseMean=r.falseList/P;
    const deltaOther=1-late.filter(q=>q!==p).reduce((v,q)=>v*(1-1/q),1);
    const falseCap=(p-1)*deltaOther**k;
    const listBound=binary(fail)+fail*Math.log(p)+r.logList/P;
    if(falseMean>falseCap+1e-10||Hrow>listBound+1e-10)throw Error("finite list inequality");
    lower+=Math.max(0,Math.log(p)-listBound);
    return {p,fail,falseMean,falseCap,Hrow,listBound};
  });
  if(Hout>upper+1e-10||Hout<lower-1e-10)throw Error("finite information sandwich");
  return {primes,H,y,k,phases:P,Hout,lower,upper,checks};
}
const cases=[];
for(const primes of [[2,3,5,7],[2,3,5,7,11],[2,3,5,7,11,13]])
 for(const [H,y] of [[10,3],[22,3],[36,5],[48,5],...(primes.length>=5?[[70,7],[110,7]]:[])])
  for(const k of [1,2,3])cases.push(distribution(primes,H,y,k));
console.log(JSON.stringify({phaseExperiments:cases.reduce((s,r)=>s+r.phases,0),cases},null,2));
