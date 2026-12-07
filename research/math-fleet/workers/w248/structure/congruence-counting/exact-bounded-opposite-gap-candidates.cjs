'use strict';
const {denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
function enumerate(rows,limit=55){
 const K=Math.ceil(limit/2),levels=new Map();
 for(const {n,ks}of rows){if(!ks.length)continue;const pairs=[];for(const k of ks){pairs.push([k,k]);if(ks.includes(k+1))pairs.push([k,k+1]);}
 const d=new Uint8Array(2*Math.max(...ks)+1).fill(255);for(const [a,b]of pairs){if(a+b<=limit||2*(a+b)>n)throw Error('direct cyclic gap');}
 levels.set(n,{d,pairs});}
 const stats=denseCongruenceClasses(K,Math.min(...levels.keys()),0,2**20,null,(n,s,a,b,c,d,length)=>{if(length>limit)return;
 let e=Math.abs((b*c-a*d)%n);e=Math.min(e,n-e);const t=levels.get(n).d;if(e<t.length&&t[e]>length)t[e]=length;
 },{translationsOnly:true,acceptLevel:n=>levels.has(n)});delete stats.levels;
 const found=[];for(const [n,{d,pairs}]of levels){const a=pairs.filter(([x,y])=>d[x+y]<=limit).map(([x,y])=>[x,y,d[x+y]]);if(a.length)found.push({n,pairs:a});}
 return {limit,stats,rows:found};
}module.exports={enumerate};
