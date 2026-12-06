"use strict";
// Decide whether one free row of weight h makes a rational cofactor N/D flat.
// A finite cap returns unknown when the graph has not yet been exhausted.
function decide(N,D,h,cap=100000){
 const valid=p=>Array.isArray(p)&&p.length>0&&p.every(Number.isSafeInteger)&&p[0]===1;
 if(!valid(N)||!valid(D)||!Number.isSafeInteger(h)||h<1||!Number.isSafeInteger(cap)||cap<1)throw Error("invalid rational input");
 const n=N.map(BigInt),d=D.map(BigInt),cLen=d.length-1,aLen=Math.floor((n.length-1)/h);
 const start={c:Array(cLen).fill(0),a:Array(aLen).fill(0)};
 function step(state,sign){
  const c=state.c.slice(),a=[sign,...state.a],block=[];
  for(let r=0;r<h;r++){
   let v=0n;for(let j=r;j<n.length;j+=h)v+=n[j]*BigInt(a[(j-r)/h]);
   for(let j=1;j<d.length;j++)v-=d[j]*BigInt(c[j-1]);
   if(v< -1n||v>1n)return null;
   block.push(Number(v));c.unshift(Number(v));c.length=cLen;
  }
  return {state:{c,a:a.slice(0,aLen)},block};
 }
 const first=step(start,1);if(!first)return {result:"impossible",states:0};
 const key=s=>s.c.join(",")+"/"+s.a.join(",");
 const active=new Map(),dead=new Set(),stack=[];
 function push(state,sign,block){
  const id=key(state);active.set(id,stack.length);
  stack.push({state,sign,block,id,choice:0});
 }
 push(first.state,1,first.block);
 while(stack.length){
  const f=stack[stack.length-1];
  if(f.choice===2){dead.add(f.id);active.delete(f.id);stack.pop();continue;}
  const sign=f.choice++===0?1:-1,next=step(f.state,sign);
  if(!next)continue;const id=key(next.state);
  if(active.has(id)){
   const split=active.get(id)+1;
   const full=stack.concat([{sign,block:next.block}]);
   return {result:"possible",states:active.size+dead.size,
    input:{prefix:full.slice(0,split).map(v=>v.sign),cycle:full.slice(split).map(v=>v.sign)},
    output:{prefix:full.slice(0,split).flatMap(v=>v.block),cycle:full.slice(split).flatMap(v=>v.block)}};
  }
  if(dead.has(id))continue;
  if(active.size+dead.size>=cap)return {result:"unknown",states:cap};
  push(next.state,sign,next.block);
 }
 return {result:"impossible",states:dead.size};
}
function multiply(a,b){
 const c=Array(a.length+b.length-1).fill(0n);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=BigInt(a[i])*BigInt(b[j]);
 return c;
}
function numerator(seq,stride){
 const L=stride*seq.cycle.length,M=stride*seq.prefix.length;
 const p=Array(M+L+1).fill(0n);
 seq.prefix.forEach((v,i)=>{p[stride*i]+=BigInt(v);p[stride*i+L]-=BigInt(v);});
 seq.cycle.forEach((v,i)=>{p[M+stride*i]+=BigInt(v);});
 return p;
}
function verify(N,D,h,cert){
 if(cert.result!=="possible"||cert.input.prefix[0]!==1||cert.output.prefix[0]!==1)return false;
 const a=cert.input,c=cert.output;
 if(!a.cycle.length||h*a.prefix.length!==c.prefix.length||h*a.cycle.length!==c.cycle.length||
  [...a.prefix,...a.cycle].some(x=>x!==1&&x!==-1)||
  [...c.prefix,...c.cycle].some(x=>x!==0&&x!==1&&x!==-1))return false;
 const lhs=multiply(N,numerator(a,h)),rhs=multiply(D,numerator(c,1));
 for(let i=0;i<Math.max(lhs.length,rhs.length);i++)if((lhs[i]??0n)!==(rhs[i]??0n))return false;
 return true;
}
module.exports={decide,verify,multiply};