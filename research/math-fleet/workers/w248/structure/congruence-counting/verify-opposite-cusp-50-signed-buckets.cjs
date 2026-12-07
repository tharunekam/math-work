'use strict';
const {denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
const {cyclicDistances}=require('./verify-opposite-splits-through-46.cjs');
function test(n,ks,mixed,threshold){
 const cap=Math.max(...ks)+2,rows=[];for(const k of ks){
  if(mixed[k]<=k){rows.push([k,'mixed',mixed[k]]);continue;}
  const D=Math.min(k+2,mixed[k]);let preceding=0,terminal=0,far=null;
  for(let e=0;e<mixed.length;e++){const a=Math.min(e,mixed[e]),b=Math.min(e+2,mixed[e]);
   if(b>D){far=[e,Math.min(b,cap+1)];break;}
   const wt=e===0||2*e===n?1:2;
   for(const t of [a,b]){if(t===D)terminal+=wt;if(t+1===D)preceding+=wt;}
  }
  if(far){rows.push([k,'signed-diameter',D,far[0],far[1]]);continue;}
  const kind=terminal>threshold?'terminal':preceding>=threshold?'preceding':'unresolved';
  rows.push([k,kind,D,preceding,terminal]);
 }return rows;
}
function bucket(catalogue,lo,hi,mode='together',threshold=76){
 const queries=catalogue.rows.filter(r=>r.difficult.length).map(r=>({n:r.n,ks:r.difficult,L:Math.max(...r.difficult)+2})).filter(r=>r.L>=lo&&r.L<=hi);
 return solve(queries,mode,threshold);
}
function solve(queries,mode='together',threshold=76){
 if(!queries.length)throw Error('empty interval');
 const table=new Map(),qmap=new Map(),details=[],stats=[];
 if(mode==='together'){
  for(const r of queries){if(qmap.has(r.n))throw Error('duplicate level');qmap.set(r.n,r);const a=new Uint8Array(1+Math.floor(r.n/2));a.fill(255);table.set(r.n,a);}
  const cap=Math.max(...queries.map(r=>r.L)),z=denseCongruenceClasses(Math.ceil(cap/2),Math.min(...qmap.keys()),0,2**20,null,(n,sign,a,b,c,d,len)=>{
   if(len>qmap.get(n).L)return;let e=Math.abs((b*c-a*d)%n);e=Math.min(e,n-e);const t=table.get(n);if(len<t[e])t[e]=len;
  },{acceptLevel:n=>qmap.has(n),translationsOnly:true});
  const {levels,...stat}=z;stats.push(stat);
 }else if(mode!=='separate')throw Error('invalid mode');
 for(const {n,ks,L} of queries){let t;if(mode==='separate'){const z=cyclicDistances(n,L);t=z.mixed;stats.push({n,L,halfwords:z.halfwords,pairTests:z.pairTests});}else t=table.get(n);
  details.push({n,L,rows:test(n,ks,t,threshold)});
 }const counts={},unresolved=[];for(const r of details)for(const v of r.rows){counts[v[1]]=(counts[v[1]]||0)+1;if(v[1]==='unresolved')unresolved.push([r.n,...v]);}
 return {mode,threshold,stats,details,counts,unresolved};
}
if(require.main===module){const ledger=require('./opposite-cusp-50-euclidean-ledger.json');console.log(JSON.stringify(bucket(ledger,Number(process.argv[2]),Number(process.argv[3]),process.argv[4]||'together')));}
module.exports={test,bucket,solve};
