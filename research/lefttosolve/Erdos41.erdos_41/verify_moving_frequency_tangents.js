// Node 18+. Check genuine signed mark inheritance exactly, and sample the
// Riemann/character limits for stationary, torsion, fast and slow markings.
"use strict";
function insist(c,s){if(!c)throw Error(s);}
function integerMarks(){
  const sites=Array.from({length:10},(_,i)=>4**i);
  const q=[5,13,16], mult=[2,7,5];
  const mark=x=>q.map((v,i)=>((x*mult[i]%v)+v)%v);
  const s3=new Map(),proper=new Map();
  let representations=0;
  for(const a of sites)for(const b of sites)for(const c of sites){
    for(const sign of [-1,1]){
      const val=a+b+sign*c, m=mark(val);
      const A=mark(a),B=mark(b),C=mark(c);
      insist(m.every((x,i)=>((A[i]+B[i]+sign*C[i]-x)%q[i])===0),"mark homomorphism");
      ++representations;
      if(sign<0&&(a===c||b===c))continue;
      const data=sign>0?s3:proper, key=val+"/"+m.join("/");
      data.set(key,1+(data.get(key)||0));
    }
  }
  const maxPlus=Math.max(...s3.values()),maxProper=Math.max(...proper.values());
  insist(maxPlus===6&&maxProper===2,"true multiplicity");
  return {distinctSites:sites.length,exactMarkedRepresentations:representations,maxPlus,maxProper};
}
function mean(N,theta,k){
  const angle=2*Math.PI*theta.reduce((s,v,i)=>s+v*k[i],0);
  let x=0,y=0;
  for(let n=0;n<N;++n){x+=Math.cos(n*angle);y+=Math.sin(n*angle);}
  return [x/N,y/N];
}
function exactIntegral(x){
  if(!x)return [1,0];
  const a=2*Math.PI*x;return [Math.sin(a)/a,(1-Math.cos(a))/a];
}
function test(){
  const N=16384, theta=[0.5+1/N,Math.SQRT2,2*Math.SQRT2+3/N,1/128];
  let fast=0,slow=0,maxFast=0,maxSlow=0;
  for(let a=-2;a<=2;++a)for(let b=-2;b<=2;++b)for(let c=-2;c<=2;++c)for(let d=-2;d<=2;++d){
    const k=[a,b,c,d], observation=mean(N,theta,k);
    const resonance=b+2*c===0&&(64*a+d)%128===0;
    const reference=resonance?exactIntegral(a+3*c):[0,0];
    const error=Math.hypot(observation[0]-reference[0],observation[1]-reference[1]);
    if(resonance){++slow;maxSlow=Math.max(maxSlow,error);}
    else{++fast;maxFast=Math.max(maxFast,error);}
  }
  insist(maxSlow<1e-9&&maxFast<0.12,"finite character replay");
  return {jointCharacters:fast+slow,resonant:slow,nonresonant:fast,
    maxObservedFastError:Number(maxFast.toPrecision(4)),maxObservedSlowError:Number(maxSlow.toPrecision(4))};
}
function run(){return {genuineCaps:integerMarks(),movingFrequency:test()};}
console.log(JSON.stringify(run(),null,2));