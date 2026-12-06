"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
function withBlock(s,blocks){
 const needle="const v=Number(y.endpoint[0]*10000000n/y.endpoint[1]);";
 if(!s.includes(needle))throw Error("direct interface");
 const add=`const grid=${JSON.stringify(blocks)},row=grid[N].rows.find(v=>v[0]*N*N>=1000*L);
 if(!row)throw Error("block cap");const gainMicro=y.gain[0]*1000000n/y.gain[1];
 const den=BigInt(N*N)*256000000n,num=BigInt(L)*(256n*gainMicro-1000000n);if(num<0n)throw Error("capacity gain sign");
 let pn=1n,pd=1n,sn=1n,sd=1n;for(let k=1n;k<=5n;k++){pn*=num;pd*=den*k;sn=sn*pd+pn*sd;sd*=pd;}
 const refl=Number(BigInt(row[1])*sn/(100000n*sd));
 if(refl>best){best=refl;at="reflection";}if(BigInt(best)*100000n>g)break;
 `;
 return s.replace(needle,add+needle);
}
const tables={};
for(const n of [55,56]){const file="block-baseline-"+n+".json",v=JSON.parse(fs.readFileSync(file,"utf8"));assert(v.n===n&&v.capUnit===1000&&v.unit==="1000000000000");assert.deepEqual(v.rows.map(r=>r[0]),[25,35,45,48,50,52,53,54,55]);tables[n]=v;}
const output=withBlock(fs.readFileSync("coupled-energy-handoff.js","utf8"),tables);
fs.writeFileSync("energy-reflected-direct.js",output);
