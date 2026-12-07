"use strict";
const assert=require("node:assert/strict"),path=require("node:path"),root=process.argv[2]||path.join(__dirname,"research-notes/asymptotic");
const gram=require(path.join(root,"primitive-gram53")).gram,context=require(path.join(root,"conditioned-gram")).context,old=require(path.join(root,"edge-gram52")).context,rows=[];
for(let n=4;n<=9;n++){
 const g=gram(n),cache=new Map(),f=Array.from({length:n},(_,i)=>i);let seen=0,strictPast=0,rowWins=0,leftWins=0;
 function prepare(L){
  const u=["past","row","left"].map(mode=>context(n,L,g,mode)),p=old(n,L,g),idx=Array(n),previous=Array(n);
  for(let d=1;d<n;d++){const z=u[0].rows[d];idx[d]=new Map();for(let e=0;e<z.edges.length;e+=3)idx[d].set(z.edges[e]*n+z.edges[e+2],e);
   previous[d]=p.layer(d,z.keys,z.next,z.edges);}
  return {u,idx,previous};
 }
 function test(){
  const L=f.reduce((s,j,d)=>s+(j-d)**2,0);if(!L||L>82)return;seen++;
  if(!cache.has(L))cache.set(L,prepare(L));const {u,idx,previous}=cache.get(L);
  let id=0,s=0,P=[0],oldSum=0,pastSum=0;const sum=[0,0,0];
  for(let d=1;d<n;d++){
   const e=idx[d].get(id*n+f[d]);assert(e!==undefined);id=u[0].rows[d].edges[e+1];
   s+=f[d]-d;P.push(s);for(let k=0;k<3;k++)sum[k]+=u[k].charges[d][e/3];
   const h=Math.ceil(5*u[0].charges[d][e/3]/(6*n*n));assert(h<=previous[d][e/3]);pastSum+=h;oldSum+=previous[d][e/3];
  }
  let q=0;for(let d=1;d<n-1;d++)for(let e=1;e<n-1;e++)q+=2*P[d]*g.gram[d][e]*P[e];
  assert(sum.every(x=>q<=x));if(pastSum<oldSum)strictPast++;if(sum[1]<sum[0])rowWins++;if(sum[2]<sum[0])leftWins++;
 }
 function visit(i){if(i===n){test();return;}for(let j=i;j<n;j++){[f[i],f[j]]=[f[j],f[i]];visit(i+1);[f[i],f[j]]=[f[j],f[i]];}}
 visit(1);rows.push({n,seen,strictPast,rowWins,leftWins});
}
console.log(JSON.stringify(rows));
