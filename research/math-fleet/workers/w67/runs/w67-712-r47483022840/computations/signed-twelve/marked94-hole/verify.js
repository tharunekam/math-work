"use strict";
const fs=require("node:fs");
const path=require("node:path");
const assert=require("node:assert/strict");
const read=name=>fs.readFileSync(path.join(__dirname,name),"utf8");
const parents=JSON.parse(read("parents.json"));
const expectedFirst=JSON.parse(read("first-receipt.json"));
const expectedIndependent=JSON.parse(read("independent-receipt.json"));
const expectedTerminal=JSON.parse(read("terminal-receipt.json"));
const primary=require("./first.js");
const independent=require("./independent.js");
const terminal=require("./terminal.js");
if(process.argv.includes("--rebuild")){
  const definitions=read("prior-directed.js").split('const { readFileSync }')[0];
  const lib=Function(definitions+"\nreturn {masks,layer,forkDecision,directedLayer};")();
  const feasible=(n,edges)=>lib.forkDecision(n,edges,n*(n-1)*(n-2)/6-edges.length).exists;
  const four=[lib.masks(4,3).slice(1)];
  const five=[6,7].flatMap(e=>lib.layer(4,four,e).children);
  const six=[12,13,14].flatMap(e=>lib.layer(5,five,e).children);
  const seven=[21,22,23].flatMap(e=>lib.layer(6,six,e).children);
  const seven0=seven.filter(edges=>feasible(7,edges));
  const e33=lib.directedLayer(7,seven0,33,0).children;
  const e34=lib.layer(7,seven0.filter(edges=>edges.length>=22),34).children.filter(edges=>feasible(8,edges));
  assert.equal(e33.length,195);
  assert.equal(e34.length,4);
  assert.deepEqual(e34.concat(e33),parents);
}
const results=[],replays=[];
for(let i=0;i<parents.length;i++){
  results.push(primary.firstLifts(parents[i],i));
  replays.push(independent.independentFirst(parents[i],i));
}
assert.deepEqual(results,expectedFirst.results);
assert.deepEqual(replays,expectedIndependent.results);
const children=results.flatMap(result=>result.children);
assert.equal(children.length,1);
const final=terminal.bruteSecond(children[0]);
assert.deepEqual(final,expectedTerminal);
assert.equal(final.stats.degreeCompatible,0);
console.log(JSON.stringify({
  status:"PASS",
  primary:expectedFirst.total,
  independent:expectedIndependent.total,
  terminal:final.stats,
  reconstructed:process.argv.includes("--rebuild")
},null,2));
