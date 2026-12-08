'use strict';
const assert=require('node:assert/strict'),cases=require('./cases.json'),v=require('./kernel/original/prefix-area-counts').counts(44,116);
const finite=Object.keys(cases).map(Number).sort((x,y)=>x-y),open=Array.from({length:58},(_,i)=>2*(i+1)).filter(x=>!finite.includes(x));
for(const L of finite)assert.equal(cases[L].expected.population,v[L]);
let total=1n;for(let i=1n;i<=44n;i++)total*=i;const unresolved=open.reduce((a,L)=>a+BigInt(v[L]),0n);
console.log(JSON.stringify({order:45,finite,uniformEvenFrom:118,open,total:String(total),unresolved:String(unresolved),strictAtLeast:String(total-1n-unresolved)}));
