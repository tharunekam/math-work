'use strict';
const fs=require('fs');
const D=[[0,0],[1,0],[0,1]],U=[[1,0],[-1,0],[0,1],[0,-1]];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
function cmp(a,b){for(let j=0;j<a.length;j++)for(let k=0;k<2;k++)if(a[j][k]!==b[j][k])return a[j][k]-b[j][k];return 0;}
function canon(d){return U.map(u=>d.map(z=>mul(u,z))).sort(cmp)[0];}
function representatives(b){const A=[],B=[];for(let v=0;v<3**b;v++){if(v===(3**b-1)/2)continue;let q=v,w=[],par=0;for(let j=0;j<b;j++){const k=q%3;q=Math.floor(q/3);w.unshift(k);if(k!==0)par^=1;}(par?B:A).push(w);}
 const reps=new Map();for(const a of A)for(const c of B){const d=canon(a.map((u,j)=>[D[u][0]-D[c[j]][0],D[u][1]-D[c[j]][1]]));reps.set(JSON.stringify(d),d);}return [...reps.values()].sort(cmp);}
function values(reps,b,T,S){const g=Array.from({length:b},(_,j)=>[BigInt(T+(j+1)*S),1n]);const w=g.map((_,j)=>g.filter((_,k)=>k!==j).reduce(mul,[1n,0n]));
 return reps.map(d=>{let x=0n,y=0n;for(let j=0;j<b;j++){const z=mul(d[j].map(BigInt),w[j]);x+=z[0];y+=z[1];}return x*x+y*y;});}
const numcmp=(a,b)=>a<b?-1:a>b?1:0;
function run(records){const steps=[];for(const a of records){const b=a.b,reps=representatives(b),rows=[],witnesses=[];if(reps.length!==a.generic)throw Error('gram');for(const S of [...new Set(a.rows.map(r=>r[1]))].sort((a,b)=>a-b)){
 const samples=Array.from({length:2*b-1},(_,T)=>values(reps,b,T,S));const fp=reps.map((_,j)=>samples.map(a=>String(a[j])).join(','));const classes=new Set(fp).size;let extra=0,max_loss=0;
 for(const r of a.rows){const [T,s,n,K,P,ns,h]=r;if(s!==S)continue;const v=values(reps,b,T,S),labels=new Set(v);if(labels.size!==K||K>classes)throw Error('palette');let hv=0n;for(const L of [...labels].sort(numcmp))hv=(1000003n*hv+L)%((1n<<127n)-1n);if(String(hv)!==h)throw Error('hash');
 if(K<classes){extra++;max_loss=Math.max(max_loss,classes-K);if(witnesses.length<4){const m=new Map();for(let j=0;j<v.length;j++){if(!m.has(v[j]))m.set(v[j],new Map());m.get(v[j]).set(fp[j],reps[j]);}
  const [L,group]=[...m].sort((a,b)=>numcmp(a[0],b[0])).find(([_,g])=>g.size>1);const ws=[...group];witnesses.push({T,S,L:String(L),d:ws[0][1],e:ws[1][1],d_values:ws[0][0].split(','),e_values:ws[1][0].split(',')});}}}
 rows.push({S,formal:classes,valid:a.rows.filter(r=>r[1]===S).length,nongeneric:extra,max_loss});}
 steps.push({b,gram:reps.length,rows,nongeneric:rows.reduce((s,r)=>s+r.nongeneric,0),formal_loss_steps:rows.filter(r=>r.formal<reps.length).map(r=>r.S),witnesses});}
 const C=[];for(let x=-2;x<=2;x++)for(let y=-1;y<=1;y++)if(Math.abs(x)!==2||y===0)C.push([x,y]);const ns=[...new Set(C.flatMap(([x,y])=>C.map(([u,v])=>(x-u)**2+(y-v)**2)))].sort((a,b)=>a-b);if(C.length!==11||ns.at(-1)!==16||ns.includes(13))throw Error('norm13');return {steps,product_difference_norms:ns};}
console.log(JSON.stringify(run(JSON.parse(fs.readFileSync('results.json','utf8')))));
