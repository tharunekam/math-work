"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const {canonicalDirected,fromRows}=require("./canonical.js");
const {independentMarkedV}=require("./independent-V.js");
const {growMarkedEight,enumerateW,extendMarkedV}=require("./observed-search.js");
const {boundedRows}=require("./prior-rows.js");
const manifest=read("summary.json"),listed=read("high-W-rows.json"),expected=read("high-W-independent.json");
const canonical=read("canonical-W.json"),byKey=new Map(),seen=new Set();
for(let i=0;i<listed.length;i++){
  const W=fromRows(listed[i]);
  assert.ok(W.ordinary.length===64||W.ordinary.length===65);
  assert.ok(W.degrees.every(d=>18<=d&&d<=21));
  const label=W.rows.join(",");assert.ok(!seen.has(label));seen.add(label);
  assert.deepEqual(independentMarkedV(W),expected.results[i]);
  const can=canonicalDirected(W.rows),key=can.rows.join(",");
  byKey.set(key,(byKey.get(key)||0)+1);
}
assert.equal(byKey.size,canonical.types.length);
for(const type of canonical.types){
  assert.equal(byKey.get(type.rows.join(",")),type.multiplicity);
  assert.deepEqual(independentMarkedV(fromRows(type.rows)),type.terminal);
}
if(process.argv.includes("--ancestry")){
  const encountered=[];
  function observe(W){encountered.push(W.rows.join(","));}
  let offset=0;
  for(const [input,kind]of [["eight30.json","low"],["eight31.json","middle"],["eight-high.json","high"]]){
    const parents=read(input);
    const expected=kind==="low"?Array.from({length:12},(_,i)=>read("eight30-"+String(i).padStart(2,"0")+".json")).flat():read(kind==="middle"?"eight31-receipt.json":"higher-eight-receipt.json");
    assert.equal(expected.length,parents.length);
    for(let i=0;i<parents.length;i++){
      const actual=growMarkedEight(parents[i],i,true,observe);
      assert.deepEqual(actual,expected[i]);
    }
  }
  const parents47=read("E47-H0.json"),totals={parents:parents47.length,orientations:0,degreeChoices:0,k4Free:0};
  for(let i=0;i<parents47.length;i++){
    boundedRows(9,parents47[i],0,rows=>{
      totals.orientations++;
      const growth=enumerateW(parents47[i],rows,65,i);
      totals.degreeChoices+=growth.stats.degreeChoices;totals.k4Free+=growth.stats.k4Free;
      for(const W of growth.children){observe(W);assert.equal(extendMarkedV(W).stats.k4Free,0);}
    });
  }
  assert.deepEqual(totals,read("higher47-receipt.json").W);
  assert.deepEqual(encountered.sort(),Array.from(seen).sort());
}
console.log(JSON.stringify({status:"PASS",rooted:listed.length,canonicalTypes:byKey.size,direct:expected.totals,canonical:canonical.summary.terminal,ancestry:process.argv.includes("--ancestry")},null,2));
