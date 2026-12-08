"use strict";
function fibonacciLucas(n,p){
 let a=0n,b=1n;
 for(const bit of n.toString(2)){const x=a*(2n*b-a)%p,y=(a*a+b*b)%p;
  if(bit==="0"){a=x;b=y;}else{a=y;b=(x+y)%p;}}
 return ((2n*b-a)%p+p)%p;
}
function doublingLucas(n,p){
 let a=2n,b=1n,sign=1n;
 for(const bit of n.toString(2)){const x=(a*b-sign)%p;if(bit==="0"){a=(a*a-2n*sign)%p;b=x;sign=1n;}
  else{a=x;b=(b*b+2n*sign)%p;sign=-1n;}}
 return (a+p)%p;
}
function trialPrime(p){if(p<2||p%2===0)return p===2;for(let k=3;k*k<=p;k+=2)if(p%k===0)return false;return true;}
function smallEventPrimes(support,mode,B,dual){
 const n=mode*support.reduce((a,b)=>a*b,1);if(!Number.isSafeInteger(B*n+1)||B%2||n%2===0)throw Error("invalid screen range");
 const small=dual?[3,5,7,11,13,17,19]:[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67];
 const hits=[],trace=dual?doublingLucas:fibonacciLucas;
 for(let j=1;j<=B/2;j++){const k=dual?B/2+1-j:j;for(const sign of dual?[1,-1]:[-1,1]){const p=2*k*n+sign;
   if(small.some(q=>p!==q&&p%q===0))continue;
   if(trace(n,BigInt(p))===0n&&trialPrime(p))hits.push(p);
 }}
 return hits.sort((a,b)=>a-b);
}
function torusScreen(R,B){
 return Object.keys(R).map(key=>{const support=key.split(",").map(Number);
  const modes=[1,3].map(mode=>{const a=smallEventPrimes(support,mode,B,false),b=smallEventPrimes(support,mode,B,true);
   if(JSON.stringify(a)!==JSON.stringify(b))throw Error("small event screen "+key);
   return {mode,lower:B*mode*support.reduce((x,y)=>x*y,1),hits:a};});return {support,modes};
 });
}
function cubeFloor(n){
 let lo=0n,hi=1n;while(hi**3n<=n)hi*=2n;
 while(hi-lo>1n){const mid=(hi+lo)/2n;if(mid**3n<=n)lo=mid;else hi=mid;}
 return lo;
}
function torusLimit(M,d,lower){
 const v=BigInt(M)*BigInt(d),a=cubeFloor(864n*v),b=48n*v/BigInt(lower);
 return Number(a>b?a:b);
}
function remainingRegion(support,freeSize,remaining,known,screen){
 const D=support.reduce((a,b)=>a*b,1),d=freeSize;let side=0,joint=0;
 for(const [i,m] of screen.modes.entries()){
  const mode=m.mode,oldJoint=mode===3?d:2*d,pts=known.filter(z=>z.mode===mode);
  const ids=new Set(pts.map(z=>String(z.prime))),small=Math.min(remaining[i],m.hits.filter(p=>!ids.has(String(p))).length);
  const large=remaining[i]-small,perSide=Math.min(d,torusLimit(D,d,m.lower)),perJoint=mode===3?Math.min(oldJoint,2*perSide,torusLimit(3*D,d,m.lower)):2*perSide;
  side+=small*d+large*perSide;joint+=small*oldJoint+large*perJoint;
 }
 return {side,joint};
}
function exactOrderHits(group){
 const D=group.support.reduce((a,b)=>a*b,1);
 return {...group,modes:group.modes.map(m=>{const n=m.mode*D,ds=m.mode===3?[3,...group.support]:group.support;
  return {...m,hits:m.hits.filter(p=>ds.every(q=>fibonacciLucas(n/q,BigInt(p))!==0n))};
 })};
}
function symmetricCap(D,d,mode,phase,prime,joint){
 const ambient=joint&&mode===3?3*D:D,xlarge=2*mode*D;
 let a=Math.min(torusLimit(ambient,d,prime),Math.floor(torusLimit(xlarge,d,prime)/2));
 if(mode===3&&phase%3!==0)a=Math.min(a,Math.floor(torusLimit(ambient,3*D,prime)/2),Math.floor(torusLimit(xlarge,3*D,prime)/4));
 return Math.min(d,a);
}
function symmetricRegion(support,d,remaining,known,screen,phase){
 const D=support.reduce((a,b)=>a*b,1);let side=0,joint=0;
 for(const [i,m] of screen.modes.entries()){
  const mode=m.mode,r=remaining[i],used=new Set(known.filter(z=>z.mode===mode).map(z=>String(z.prime))),small=m.hits.filter(p=>!used.has(String(p)));
  function estimate(isJoint){const cap=p=>isJoint&&mode===1?2*symmetricCap(D,d,mode,phase,p,false):symmetricCap(D,d,mode,phase,p,isJoint),
    bulk=cap(m.lower),extra=small.map(p=>Math.max(0,cap(p)-bulk)).sort((a,b)=>b-a).slice(0,r);
   return r*bulk+extra.reduce((a,b)=>a+b,0);}
  const single=estimate(false);side+=single;joint+=Math.min(estimate(true),2*single);
 }
 return {side,joint};
}
module.exports={smallEventPrimes,torusScreen,cubeFloor,torusLimit,remainingRegion,exactOrderHits,symmetricCap,symmetricRegion};
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
 const z=read("torus-small-event-primes.json"),R=read("mixed-model-inputs.json").data.R;
 if(JSON.stringify(torusScreen(R,z.multiplier))!==JSON.stringify(z.groups))throw Error("exceptional prime replay");console.log(z.groups.length,z.multiplier);}
