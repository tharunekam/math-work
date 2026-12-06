'use strict';
const assert=require('node:assert/strict');

function variationReplay() {
 let seed=7913421;
 const next=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
 const pc=t=>{let c=0;while(t){c+=t%2;t=Math.floor(t/2);}return c;};
 function gcd(a,b){while(b){const s=a%b;a=b;b=s;}return a<0n?-a:a;}
 function rational(a,b){const g=gcd(a,b);return[a/g,b/g];}
 function diff(x,y){return rational(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);}
 function add(x,y){return rational(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);}
 function knots(lines){
   const minima=new Map();for(const [s,c]of lines)minima.set(s,Math.min(minima.get(s)??Infinity,c));
   const hull=[];for(const [s,c]of [...minima].sort((a,b)=>a[0]-b[0])){
     let x=null;
     while(hull.length){const prev=hull.at(-1);x=[c-prev.c,s-prev.s];if(!prev.x||x[0]*prev.x[1]>prev.x[0]*x[1])break;hull.pop();}
     hull.push({s,c,x:hull.length?x:null});
   }return hull.slice(1).map(entry=>entry.x);
 }
 const value=(lines,t)=>Math.min(...lines.map(([s,c])=>c*t[1]-s*t[0]));
 function change(A,B){
  const pts=[...knots(A),...knots(B)].sort((x,y)=>x[0]*y[1]-y[0]*x[1]);
  let old=null,total=[0n,1n],up=true,down=true;
  for(const x of pts){
    const y=rational(BigInt(value(A,x)-value(B,x)),BigInt(x[1]));
    if(old){const d=diff(y,old);if(d[0]>0n)down=false;if(d[0]<0n)up=false;total=add(total,[d[0]<0n?-d[0]:d[0],d[1]]);}
    old=y;
  }return{total,up,down};
 }
 let stepMonotonicity=0,completeVariation=0,integerClassBounds=0,layerBounds=0;
 for(let rep=0;rep<250;rep++){
  const n=2+next(7),pool=Array.from({length:27},(_,i)=>i+1),a=Array.from({length:n},()=>pool.splice(next(pool.length),1)[0]),v=a.map(()=>1+next(13));
  const list=[];for(let s=0;s<2**n;s++){let q=0,e=0,w=0;for(let i=0;i<n;i++)if(s&(1<<i)){q++;e+=a[i]+1;w+=v[i];}list.push([w,e,q]);}
  const zero=list.map(([w,e])=>[w,e]);
  for(const d of [1,3]){
    const penalty=Array.from({length:n+1},(_,q)=>pc(d-1)-pc(d-1+q));
    let before=zero;for(let i=1;i<=n;i++){
      const after=list.map(([w,e,q])=>[w,e+penalty[Math.min(q,i)]]);
      const {total,up,down}=change(after,before);
      const limit=Math.abs(penalty[i]-penalty[i-1]);if(!(up||down)||total[0]>BigInt(limit)*total[1])throw Error('single crossing');
      stepMonotonicity++;before=after;
    }
    const {total}=change(before,zero);if(total[0]>BigInt(n)*total[1])throw Error('total variation');
    completeVariation++;
  }
 }
 for(let s=0;s<=500;s++){
   const chordTwice=Math.floor((s-1)**2/4);
   if(4*chordTwice<s*s-2*s)throw Error('chord count');integerClassBounds++;
 }
 for(let rep=0;rep<1600;rep++){
  const j=8+next(150),k=7+next(j-6),types=1+next(25),h=Array(types).fill(0);
  for(let i=0;i<j;i++)h[next(types)]++;
  const second=h.reduce((v,a)=>v+a*a,0);
  if(second>(k+1)*(4*k+6*j))continue;
  const cap=5*(k+1),captured=h.reduce((v,a)=>v+Math.min(a,cap),0);
  if(2*captured<j)throw Error('layer capture');layerBounds++;
 }return{stepMonotonicity,completeVariation,integerClassBounds,layerBounds};
}
module.exports={variationReplay};
if(require.main===module){const result=variationReplay();assert.deepEqual(result,require('./velocity-variation-check.json'));console.log(result);}
