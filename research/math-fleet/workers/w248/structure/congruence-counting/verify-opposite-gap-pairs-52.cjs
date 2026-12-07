'use strict';
const {denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
function gapPairs(exact){
 const levels=new Map(),targets=new Map();
 for(const r of exact.details)for(const [k,tag,options] of r.rows)if(tag==='undecided')for(const [D,t,T,P,U] of options)if(t==='undecided'){
  if(!levels.has(r.n))levels.set(r.n,{n:r.n,D,splits:[],circleTerminal:T,precedingBound:P,tailBound:U});
  const q=levels.get(r.n);if(q.D!==D||q.circleTerminal!==T||q.precedingBound!==P||q.tailBound!==U)throw Error('inconsistent circle');q.splits.push(k);
 }
 const mod=(x,n)=>Math.min(x%n,n-x%n);
 for(const [n,q]of levels){const m=new Map();for(const i of q.splits)for(const j of q.splits)if(i<=j){const e=mod(i+j,n);if(e<=52)throw Error('integral gap');m.set(e,53);}targets.set(n,m);}
 const z=denseCongruenceClasses(26,Math.min(...levels.keys()),0,2**20,null,(n,s,a,b,c,d,len)=>{
  if(len>52)return;const e=mod(Math.abs(b*c-a*d),n),t=targets.get(n);if(t.has(e)&&t.get(e)>len)t.set(e,len);
 },{translationsOnly:true,acceptLevel:n=>levels.has(n)});
 const rows=[];for(const [n,q] of levels){const pairs=[];for(const i of q.splits)for(const j of q.splits)if(i<=j)pairs.push([i,j,targets.get(n).get(mod(i+j,n))]);rows.push({...q,pairs});}
 const {levels:_,...scan}=z;return {scan,rows};
}
if(require.main===module)console.log(JSON.stringify(gapPairs(require('./opposite-52-exact-signed-circle-candidates.json'))));module.exports={gapPairs};
