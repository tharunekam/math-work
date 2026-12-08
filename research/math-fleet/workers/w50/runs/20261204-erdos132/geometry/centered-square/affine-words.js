'use strict';
const f=(a,x=0,y=0,r=0)=>[a,x,y,r].map(BigInt),add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),sc=(a,k)=>a.map(v=>v*BigInt(k)),key=a=>a.join();
const old=[f(1),f(2),f(4)],K=[...old,f(0,0,0,1),f(1,2,0,1),f(1,-2,0,1),f(1,0,2,1),f(1,0,-2,1)];
function types(diagonal=false){const out=[];for(let r=0;r<8;r++)for(let a=0;a<8;a++)for(let b=a+1;b<8;b++){
 if(diagonal){out.push({r,p:[[a,b],[a,b]],diag:true});continue;}
 for(let c=a+1;c<8;c++)for(let d=c+1;d<8;d++)if(c!==b&&d!==b)out.push({r,p:[[a,b],[c,d]],diag:false});}return out;}
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function canon(a){let g=a.reduce(gcd,0n);if(!g)return a;const lead=a.find((v,i)=>i&&v)||a[0];if(lead<0n)g=-g;return a.map(v=>v/g);}
function rref(input){
 const rows=[];for(let v of input){v=canon(v.slice());for(const [j,r]of rows)if(v[j])v=canon(sub(sc(v,r[j]),sc(r,v[j])));
  const j=v.findIndex((x,i)=>i>0&&x!==0n);if(j<0){if(v[0])return null;continue;}
  for(const q of rows)if(q[1][j])q[1]=canon(sub(sc(q[1],v[j]),sc(v,q[1][j])));
  rows.push([j,v]);rows.sort((a,b)=>a[0]-b[0]);}
 return rows;
}
function affine(seed,word){const q=add(sc(seed[word.r],2),seed[0].map((_,i)=>i?0n:2n));return word.p.map(([i,j])=>sub(add(seed[i],seed[j]),q));}
function section(rows){const vars=rows[0]?.[1].length-1||3,free=Array.from({length:vars},(_,i)=>i+1).filter(j=>!rows.some(q=>q[0]===j)),D=rows.reduce((a,v)=>a*v[1][v[0]]/gcd(a,v[1][v[0]]),1n);
 const forms=Array.from({length:vars},(_,i)=>{const j=i+1,q=rows.find(v=>v[0]===j);if(q)return [-q[1][0],...free.map(k=>-q[1][k])].map(x=>x*(D/q[1][j]));return [0n,...free.map(k=>k===j?D:0n)];});return {free,D,forms};}
function pull(e,s){const v=s.free.map(()=>0n);v.unshift(s.D*e[0]);for(let j=0;j<s.forms.length;j++)for(let i=0;i<v.length;i++)v[i]+=e[j+1]*s.forms[j][i];return v;}
function completeAxes(seed,baseRadius){const lines=new Map(),points=new Map(),flat=[];
 for(const w of types()){if(w.r===baseRadius)continue;const r=rref(affine(seed,w));if(!r)continue;const s=section(r),L=seed.map(k=>pull(k,s));if(L.some(v=>v.every(x=>!x))||new Set(L.map(key)).size!==8)continue;
  const id=r.map(a=>a[1].join()).join('|'),map=r.length===2?points:lines;if(!r.length){flat.push(w);continue;}
  if(!map.has(id))map.set(id,{r,w:[]});map.get(id).w.push(w);}
 return {lines:[...lines.values()],points:[...points.values()],flat};}
module.exports={f,add,sub,sc,key,gcd,canon,rref,section,pull,old,K,types,affine,completeAxes};