'use strict';
const {denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
function simultaneousCyclic(dense,queries){
 if(!queries.length)return {detailed:[],survivors:[]};
 const cap=new Map(),nearest=new Map(),detailed=[],survivors=[];
 for(const {n,difficult} of queries){if(!difficult.length)continue;cap.set(n,Math.max(...difficult)+2);const table=new Uint8Array(1+Math.floor(n/2));table.fill(255);nearest.set(n,table);}
 const bound=Math.max(...cap.values()),limit=Math.ceil(bound/2);
 const q=dense(limit,Math.min(...cap.keys()),0,2**20,null,(n,sgn,a,b,c,d,len)=>{
  if(len>cap.get(n))return;let e=Math.abs((b*c-a*d)%n);e=Math.min(e,n-e);const tab=nearest.get(n);if(len<tab[e])tab[e]=len;
 },{acceptLevel:n=>cap.has(n),translationsOnly:true});
 for(const {n,difficult} of queries){const tab=nearest.get(n);if(!tab)continue;const rows=[];
  for(const k of difficult){if(tab[k]<=k){rows.push([k,'mixed',tab[k]]);continue;}
   const D=Math.min(k+2,tab[k]);let e=Math.max(1,D-1);while(e<tab.length&&Math.min(e+2,tab[e])<=D)e++;
   if(e<tab.length)rows.push([k,'signed-diameter',e,D,tab[k]===255?null:tab[k],tab[e]===255?null:tab[e]]);else{rows.push([k,'unresolved']);survivors.push([n,k]);}
  }detailed.push({n,L:cap.get(n),rows});
 }const {levels:ignored,...stats}=q;return {bound,limit,stats,detailed,survivors};
}

function solve(queries){return simultaneousCyclic(denseCongruenceClasses,queries);}
module.exports={solve};
