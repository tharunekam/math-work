"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),assert=require("node:assert/strict");
const get=f=>fs.readFileSync(path.resolve(__dirname,f));
const known=JSON.parse(get("sibling-16-256-complete.json"));
const cases=JSON.parse(get("../../../fixed-primary-overlap/complete.json")).finalPairOptions;
const row=cases[known.caseIndex],C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
assert.equal(row.j,"16");assert.equal(row.j2,"256");assert.equal(row.kind,"sibling");
const low=BigInt(row.firstK),width=BigInt(row.lastK)-low+1n;
let tests=0,covered=0,params=0,product=1n;
for(const [s,d] of known.partitions.entries()){
 const firstK=Number(low+width*BigInt(s)/8n),lastK=Number(low+width*BigInt(s+1)/8n)-1;
 assert.equal(d.shard,s);assert.equal(d.firstK,firstK);assert.equal(d.lastK,lastK);params+=lastK-firstK+1;
 const raw=get("../"+d.file);assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),d.sha256);
 const data=JSON.parse(raw);
 if(s%2){const z=data.receipt;assert.equal(z.firstK,firstK);assert.equal(z.count,lastK-firstK+1);assert.equal(gcd(C,BigInt(z.residue)),1n);
  if(process.argv.includes("--full"))assert.deepEqual(require("./fast-residual-progression.cjs").scan(firstK,z.count,z.block),z);
  covered+=z.count;product=product*BigInt(z.residue)%C;
 }else{assert.ok(data.selfTest);assert.equal(data.terminal,"success");const z=data.records.find(v=>v.case===known.caseIndex&&v.shard===s);
  assert.equal(z.firstK,firstK);assert.equal(z.lastK,lastK);assert.equal(z.cofactorDivisors,0);tests+=z.modularTests;}
}
assert.equal(known.partitions.length,8);assert.equal(known.parameters,params);assert.equal(known.nativeMontgomeryTests,tests);
assert.equal(known.unconditionalProgressionParameters,covered);assert.equal(known.combinedUnconditionalResidue,String(product));
assert.equal(gcd(C,product),1n);console.log(params,"case parameters covered; zero eligible r.");
