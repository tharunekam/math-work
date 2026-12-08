"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const files=fs.readdirSync(__dirname).sort();
const source=fs.readFileSync(path.join(__dirname,"../../../replay-rank-six-33-tip-obstructions.cjs"),"utf8");
const [scalar,quad,check]=Function(source.slice(source.indexOf("function quadraticTrace"),source.indexOf("function exactFloorRoot"))+";return [tracePair,quadraticTrace,cTipProfile]")();
const plan=read("plan.json");
const cover=new Map(plan.greedyCover.map(row=>[row.d,new Set(row.pool)]));
const roots=new Set(read("new-root-products.json").map(row=>row.tip));
let checked=0;
for(const f of files.filter(f=>/^direct-\d+\.json$/.test(f))){
 for(const row of read(f)){
   assert.deepEqual([...cover.get(row.d)],row.pool);
   const expected={exponentBits:row.exponentBits,rows:[row.scalar]};
   assert.equal(row.scalar.gcd,"1");
   assert.deepEqual(row.scalar,row.quadratic);
   assert.deepEqual(check([row.d],row.pool,scalar),expected);
   assert.deepEqual(check([row.d],row.pool,quad),expected);
   checked++;
 }
}
assert.equal(checked,68);
function covered(product,factors) {
 assert.equal(factors.reduce((x,q)=>x*BigInt(q),1n),BigInt(product));
 return roots.has(product)||factors.some(q=>cover.has(q)&&factors.every(t=>cover.get(q).has(t)));
}
let products=0,occurrences=0;
for(const f of files.filter(f=>/^cover-inputs-/.test(f))){
 for(const [product,factors,count] of read(f)){
   assert.ok(covered(product,factors));
   products++; occurrences+=count;
 }
}
assert.equal(products,30555);assert.equal(occurrences,54449);
const middle=read("middle-cover-inputs.json");assert.equal(middle.length,24);
assert.equal(middle.reduce((cnt,z)=>cnt+z.occurrences,0),35);
middle.forEach(z=>assert.ok(covered(z.product,z.primeFactors)));
console.log("68 full independent recurrence pairs; every remaining compatible product covered in 1071 fifteen-name and 64 fourteen-name source obligations.");
