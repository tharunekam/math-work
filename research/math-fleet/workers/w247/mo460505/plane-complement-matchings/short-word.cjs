#!/usr/bin/env node
'use strict';
const {models}=require('./models-and-word.json');
const id=Array.from({length:13},(_,j)=>j),comp=(p,q)=>q.map(x=>p[x]);
function pow(p,k){let v=id;while(k-- >0)v=comp(p,v);return v;}
function ordOn(p,pts){const seen=new Set();let n=1;const gcd=(a,b)=>b?gcd(b,a%b):a;for(const x of pts)if(!seen.has(x)){let y=x,l=0;do{seen.add(y);y=p[y];l++;}while(y!==x);n=n/gcd(n,l)*l;}return n;}
const receipt=[];
for(const rows of models){const t=id.map(a=>id.map(b=>a===b?a:-1));for(const r of rows)for(const a of r)for(const b of r)if(a!==b)t[a][b]=r.find(x=>x!==a&&x!==b);const outsideBaseOrders={};let tested=0;
 for(const a of id)for(const b of id)if(a!==b){const c=t[a][b],C=t[c],P=comp(t[a],t[b]),base=comp(pow(P,5),comp(C,comp(pow(P,3),C))),v=pow(base,20);
 if(v.some((z,x)=>z!==(x===a?b:x===b?c:x===c?a:x)))throw Error('wrong cycle');
 const o=ordOn(base,id.filter(x=>x!==a&&x!==b&&x!==c));outsideBaseOrders[o]=(outsideBaseOrders[o]||0)+1;tested++;}
 receipt.push({orderedLines:tested,outsideBaseOrders});}
console.log(JSON.stringify(receipt,null,2));
