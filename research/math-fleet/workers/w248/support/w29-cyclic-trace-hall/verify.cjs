'use strict';
const {p,sets}=require('./traces.json');
const assert=require('node:assert/strict');
const mod=x=>(x%p+p)%p;
assert(Number.isSafeInteger(p)&&p>3);
for(let j=2;j*j<=p;j++)assert(p%j!==0);
const squares=new Set(Array.from({length:p},(_,x)=>x*x%p));
for(const [delta,str] of Object.entries(sets)){
 const D=str.split(' ').map(Number);
 assert(D.every(x=>Number.isSafeInteger(x)&&x>=0&&x<p));
 assert.equal(D.length,new Set(D).size);
 assert(D.every(t=>!squares.has(mod(t*t-4*Number(delta)))));
 let checked=0,minSlack=Infinity;
 for(let c=1;c<p;c++){
  const pos=D.map(t=>t*c%p).sort((a,b)=>a-b),m=pos.length;
  for(let i=0;i<m;i++)for(let k=1;k<=m;k++){
   const j=i+k-1,span=pos[j%m]+(j>=m?p:0)-pos[i];
   const slack=Math.min(p,span+3)-2*k;
   assert(slack>=0,JSON.stringify({delta,c,i,k,span,slack}));
   minSlack=Math.min(minSlack,slack);checked++;
  }
 }
 console.log(JSON.stringify({delta:Number(delta),count:D.length,checked,minSlack,matrices:p*(p-1)*D.length}));
}
