"use strict";
const q=127,A=[1,2,5,27,39];
function B3(row,mod){const seen=new Set();for(let i=0;i<row.length;i++)
 for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){const t=(row[i]+row[j]+row[k])%mod;
 if(seen.has(t))return false;seen.add(t);}return true;}
if(!B3(A,q)) throw Error("donor must be modular B3");
const pairTables=[];
for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)pairTables.push({i,j,bins:new Uint8Array(q*q)});
let regular=0,ordinary=0;
for(let u=0;u<q;u++)for(let v=0;v<q;v++){
 const jitter=A.map(a=>(u*a+v)%q),row=A.map((a,i)=>a+jitter[i]);
 for(const p of pairTables)p.bins[q*jitter[p.i]+jitter[p.j]]++;
 if(u!==q-1){regular++;if(!B3(row,q)||!B3(row,10*q))throw Error("affine certificate");}
 if(B3(row,10*q))ordinary++;}
if(pairTables.some(p=>p.bins.some(c=>c!==1)))throw Error("pairwise table");
console.log(JSON.stringify({q,A,affineDraws:q*q,uniformPairTables:pairTables.length,regular,ordinary},null,2));
