"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {closure}=require("./closure.cjs");
const {fullUniverse}=require("./separate.cjs");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
let prev=read("../rank-five-21-regular/complete.json");
for(const bits of [24,32,40,45,50,51,52,53]){
  const saved=read("pool-"+bits+".json"), actual=closure(bits);
  if(bits===53){
    const F=1238926361552897n,p=4n*F-1n;
    let residue=1n,b=2n,e=p-1n;
    for(;e;e>>=1n){if(e&1n)residue=residue*b%p;b=b*b%p}
    assert.notEqual(residue,1n);
    actual.largeFixedTest={F:String(F),onlyAdmissibleMultiplier:4,q:String(p),base:2,fermatResidue:String(residue)};
  }
  assert.deepEqual(actual,saved);
  if(![50,52,53].includes(bits))continue;
  const record=read(bits===50?"separation.json":"separation-"+bits+".json");
  assert.deepEqual(fullUniverse(actual.labels,prev),record);
  assert.equal(record.separates,true);
  prev={...prev,pool:[...new Set([...prev.pool,...actual.labels])],fixed:record.fixed,variables:record.variables};
  console.log(bits,actual.labels.length,record.total,record.poolBits,record.fixed.map(x=>x.gcd),record.variables.map(x=>x.terminalGcd));
}
