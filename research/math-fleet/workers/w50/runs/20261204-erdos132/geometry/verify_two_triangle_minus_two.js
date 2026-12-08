'use strict';
function rationalMinusTwo(){
 const P=[[13,0],[-13,13],[0,-13],[-7,-8],[15,-7],[-8,15]],seed=[6,5],norm=(x,y)=>x*x+x*y+y*y,dist=(a,b)=>norm(a[0]-b[0],a[1]-b[1]),K=new Set();for(const v of [...P,seed])for(const u of [...P,seed])if(v!==u)K.add(dist(v,u));if(K.size!==8||K.has(0))throw Error('palette');
 const V=[];for(const a of K)for(const b of K)for(const c of K){const x=b-a,y=c-b;const valid=(i,j)=>{const n=norm(x-39*i,y-39*j);return n%1521===0&&K.has(n/1521)};
 if([...P,seed].every(([i,j])=>valid(i,j)))V.push([x,y]);}
 let best=0;function dfs(n,arr){best=Math.max(n,best);for(let i=0;i<arr.length&&n+arr.length-i>best;i++){const v=arr[i];dfs(n+1,arr.slice(i+1).filter(u=>{const d=dist(v,u);return d%1521===0&&K.has(d/1521)}));}}
 dfs(0,V);const hist={},rare={};function count(selected,i){const W=[...P,seed].map(z=>z.map(x=>39*x)).concat(selected);if(W.length>=17){const counts=new Map();for(let j=0;j<W.length;j++)for(let k=0;k<j;k++){const d=dist(W[j],W[k]);counts.set(d,(counts.get(d)||0)+1);}const r=[...counts.values()].filter(n=>n<=W.length).length;hist[W.length]=(hist[W.length]||0)+1;rare[r]=(rare[r]||0)+1;}for(let j=i;j<V.length&&W.length+V.length-j>=17;j++){const v=V[j];if(selected.every(u=>{const d=dist(u,v);return d%1521===0&&K.has(d/1521);} ))count([...selected,v],j+1);}}count([],0);return {hist,rare,scaledPalette:[...K].sort((a,b)=>a-b),individuallyPossible:V.length,totalMaximum:7+best};
}
const assert=require('node:assert/strict'),r=rationalMinusTwo();assert.equal(r.totalMaximum,18);assert.equal(Math.min(...Object.keys(r.rare).map(Number)),4);console.log(JSON.stringify(r));
