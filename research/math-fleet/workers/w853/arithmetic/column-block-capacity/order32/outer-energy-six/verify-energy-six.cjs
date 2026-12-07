"use strict";
const assert=require("node:assert/strict"),inv=require("./inventory.json").outer.map(r=>r[0]),base="./prior/prior/prior/prior";
const A=require(base+"/core/loader")(require(base+"/core/stock-inputs.json")),P=BigInt(A.get("./natural-normalized-21-169.json").rows.find(x=>x.order===32).permanent),sp=A.get("./sparse-inner-minors");
const words=[];function visit(p,cost){const free=[];for(let d=1;d<=31;d++)if(!p.includes(d))free.push(d);
 if(cost+free.reduce((s,d,i)=>s+(d-p.length-i-1)**2,0)>6)return;
 if(!free.length){if(cost===6)words.push(p);return;}for(const d of free)visit(p.concat(d),cost+(d-p.length-1)**2);}
for(const p of inv)visit(p,p.reduce((s,d,i)=>s+(d-i-1)**2,0));
assert.equal(words.length,2);const residual=[];for(const w of words.reverse()){const f=Array(32).fill(0);w.forEach((d,i)=>f[d]=i+1);while(f.length>1&&f.at(-1)===f.length-1)f.pop();const v=sp.minor(32,f);assert(v>P);residual.push({prefix:w.slice(0,f.length-1),inner:f,permanent:String(v),gap:String(v-P)});}
const row={n:32,E:6,original:"315a7a421caf544a8a246dc639946009c7fdab19",natural:String(P),residual};
assert.deepEqual(row,require("./energy-six-receipt.json"));console.log(JSON.stringify(row));