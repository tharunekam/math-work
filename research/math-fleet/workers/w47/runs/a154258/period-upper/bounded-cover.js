"use strict";
const {universe,peel}=require("./period-universe.js");
const {solveFixed}=require("../cardinal-25/period-pools/fixed-search.js");
function matrix(core,parity,n,seed) {
 let state=seed>>>0;
 function next(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0;}
 const pairs=[],seen=new Set();
 while(pairs.length<n){
  const s=next()+2,t=next()+2,oddS=s%3!==0,oddT=t%3!==0;
  if((!oddS&&!oddT)||(Number(oddS)+Number(oddT))%2===parity)continue;
  const key=s+","+t;if(seen.has(key))continue;seen.add(key);pairs.push([s,t]);
 }
 return core.map(({p,t:T})=>{
  const prime=BigInt(p),fib=[];let a=0n,b=1n;
  for(let i=0;i<T;i++){fib.push(a);[a,b]=[b,(a+b)%prime];}
  if(a!==0n||b!==1n)throw Error("state-return failure");
  const ids=new Map(),vals=[],col=new Uint32Array(n);
  for(let i=0;i<n;i++){
   const [s,t]=pairs[i],v=String((fib[s%T]+fib[t%T]**2n)%prime);
   if(!ids.has(v)){ids.set(v,vals.length);vals.push(v);}
   col[i]=ids.get(v);
  }
  return {p,T,col,vals,hist:new Int32Array(vals.length)};
 });
}
function check(D,parity,samples=24576,seed=457117,nodeLimit=20000) {
 if(!Number.isInteger(D)||D<6||D>150||![0,1].includes(parity))throw Error("invalid parameters");
 const all=universe(D),{core,layers}=peel(all);
 const result=solveFixed(matrix(core,parity,samples,seed),samples,nodeLimit,18);
 return {period_upper:D,parity,universe_count:all.length,prime_periods:all.map(r=>[r.p,r.t]),layers,
   core:core.map(r=>r.p),samples,seed,nodeLimit,search:result};
}
module.exports={check,matrix};
if(require.main===module)console.log(JSON.stringify(check(...process.argv.slice(2).map(Number)),null,2));
