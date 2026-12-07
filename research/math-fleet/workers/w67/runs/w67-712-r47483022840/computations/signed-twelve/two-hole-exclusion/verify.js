"use strict";

const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const crypto = require("node:crypto");

const read = name => fs.readFileSync(path.join(__dirname,name),"utf8");
const original = read("prior-directed.js");
const originalBlob = crypto.createHash("sha1").update("blob "+Buffer.byteLength(original)+"\0").update(original).digest("hex");
assert.equal(originalBlob,"09317b20d80f4a605c74b1ae19145a025208984d");
const definitions = original.split('const { readFileSync }')[0];
const lib = Function(definitions+"\nreturn {masks,pop,code,layer,forkDecision,directedLayer,decideLift};")();
const parents = JSON.parse(read("parents48.json"));
const expected = JSON.parse(read("receipt.json"));
const independent = require("./independent.js");

function rebuildParents(lib) {
  const stages = [];
  const feasible = (n,edges,holes) => lib.forkDecision(n,edges,n*(n-1)*(n-2)/6-edges.length-holes).exists;
  function directed(n,parents,ordinary) {
    const result=lib.directedLayer(n-1,parents,ordinary,0);
    stages.push({method:"directed",n,E:ordinary,h:0,parents:parents.length,assignments:result.assignments,choices:result.choices,labelled:result.labelled,eligible:result.children.length});
    return result.children;
  }
  const four=[lib.masks(4,3).slice(1)];
  const five=[6,7].flatMap(edges=>lib.layer(4,four,edges).children);
  const six=[12,13,14].flatMap(edges=>lib.layer(5,five,edges).children);
  const six14=six.filter(edges=>edges.length===14);
  const impossible24=lib.layer(6,six14,24);
  if(impossible24.children.length!==0) throw Error("ordinary seven-point cap");
  const six0=six.filter(edges=>feasible(6,edges,0));
  const seven=[21,22,23].flatMap(edges=>lib.layer(6,six,edges).children);
  const seven0=seven.filter(edges=>feasible(7,edges,0));
  const e20=directed(7,six0,20);
  const e32=directed(8,e20.concat(seven0),32);
  const e33=directed(8,seven0,33);
  const highParents=seven0.filter(edges=>edges.length>=22);
  const at34=lib.layer(7,highParents,34);
  const e34=at34.children.filter(edges=>feasible(8,edges,0));
  stages.push({method:"ordinary",n:8,E:34,h:0,parents:highParents.length,labelled:at34.labelled,types:at34.children.length,eligible:e34.length});
  const highEight=[];
  for(const ordinary of [35,36]) {
    const result=lib.layer(7,highParents,ordinary);
    const eligible=result.children.filter(edges=>feasible(8,edges,0));
    if(eligible.length!==0) throw Error("hole-free eight-point cap");
    highEight.push({vertices:8,ordinary,parents:highParents.length,labelled:result.labelled,types:result.children.length,eligible:eligible.length});
  }
  const parents=directed(9,e32.concat(e33,e34),48);
  return {parents,stages,highEight};
}

function checkWitness(witness) {
  if (!witness) throw Error("missing positive witness");
  const n=witness.rows.length, rows=witness.rows, ordinary=new Set(witness.child), full=(1<<n)-1;
  for(let i=0;i<n;i++) {
    if((rows[i]&~full)||(rows[i]&(1<<i))) throw Error("invalid row");
    for(let j=0;j<i;j++) if((rows[i]&(1<<j))&&(rows[j]&(1<<i))) throw Error("opposite arcs");
  }
  let holes=0,forks=0;
  for(const triple of lib.masks(n,3)) {
    let count=0;
    for(let bits=triple;bits;bits&=bits-1) {
      const bit=bits&-bits,vertex=31-Math.clz32(bit),other=triple^bit;
      if((rows[vertex]&other)===other) count++;
    }
    if(count>1||(count&&ordinary.has(triple))) throw Error("invalid ordinary/fork partition");
    if(!count&&!ordinary.has(triple)) holes++;
    forks+=count;
  }
  for(const set of lib.masks(n,4)) {
    let edges=0;
    for(let bits=set;bits;bits&=bits-1) if(ordinary.has(set^(bits&-bits))) edges++;
    if(edges===4)throw Error("tetrahedron in witness");
  }
  if(ordinary.size!==66||holes!==0)throw Error("positive witness count");
  return {vertices:n,ordinary:ordinary.size,holes,forks,arcs:rows.reduce((sum,row)=>sum+lib.pop(row),0),degrees:rows.map(lib.pop)};
}

if (process.argv.includes("--rebuild")) {
  const rebuilt = rebuildParents(lib);
  assert.deepEqual(rebuilt.parents,parents);
  assert.deepEqual(rebuilt.stages,expected.reconstruction);
  assert.deepEqual(rebuilt.highEight,expected.highEight);
}
const primary = lib.decideLift(9,parents,67,0);
assert.deepEqual(primary,expected.primary);
const secondary = independent.verifyRestricted67(parents);
assert.deepEqual(secondary,expected.independent);
const positive = lib.decideLift(9,parents,66,0);
assert.deepEqual(positive,expected.positive66);
const positiveCheck = checkWitness(positive.witness);
assert.deepEqual(positiveCheck,expected.positive66DirectCheck);
const negative = lib.decideLift(9,parents,68,0);
assert.deepEqual(negative,expected.negative68);
console.log(JSON.stringify({
  status:"PASS",
  parents:parents.length,
  primary:primary.stats,
  independent:secondary.total,
  positiveControl:positiveCheck,
  negativeControl:negative.stats,
  reconstructed:process.argv.includes("--rebuild")
},null,2));
