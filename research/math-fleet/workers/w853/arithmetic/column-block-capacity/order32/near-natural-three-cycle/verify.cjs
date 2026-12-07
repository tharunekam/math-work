"use strict";
const assert=require("node:assert/strict");
const api=require("./loader")(require("./stock-inputs.json")),b=require("./bank.json"),d=require("./ordinary-controls.json");
const natural=api.get("./natural-normalized-21-169.json").rows.find(v=>v.order===32).permanent;
const full=require("./all-first-minors").allFirstMinors(32,[0,2,3,1]);
assert.deepEqual(full,b);assert(BigInt(b.permanent)>BigInt(natural));
const sparse=api.get("./sparse-inner-minors");assert.equal(String(sparse.minor(32,b.inner)),b.permanent);
for(const c of d.checks){assert.equal(String(sparse.minor(32,b.inner,c.row,c.col)),c.minor);
 assert.equal(b.first.find(x=>x.row===c.row&&x.column===c.col).value,c.minor);}
for(let i=14;i<32;i++)assert(BigInt(b.weights[i-1])>BigInt(b.weights[i]));
if(process.argv.includes("--ordinary-tail")){
 const z=sparse.tailCertificate(32,b.inner,13);assert.equal(z.base,b.permanent);assert(z.decreasing);assert.deepEqual(z.weights,b.weights.slice(13));
}
console.log(JSON.stringify({n:32,first:[3,1,2,4,5,6,7,8,9,10,11,12],strict:"121645100408832000",permanent:b.permanent}));
