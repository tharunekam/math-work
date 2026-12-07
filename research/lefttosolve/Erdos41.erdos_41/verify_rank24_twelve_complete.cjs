'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const dir = process.argv[2] || __dirname;
const read = name => JSON.parse(fs.readFileSync(path.join(dir,name),'utf8'));
const prefix = [0,4,7,27,32,93,137,212,355,500,667,1121];
const cutoff = [3411,2662];
const shards = [
  "twentyfour-twelve-1700-1773.json",
  "twentyfour-twelve-1774-1846.json",
  "twentyfour-twelve-1847-1999.json",
  "twentyfour-twelve-2000-2149.json",
  "twentyfour-twelve-2150-2299.json",
  "twentyfour-twelve-2300-2399.json",
  "twentyfour-twelve-2400-2449.json",
  "twentyfour-twelve-2450-2499.json",
  "twentyfour-twelve-2500-2549.json",
  "twentyfour-twelve-2550-2599.json",
  "twentyfour-twelve-2600-2649.json",
  "twentyfour-twelve-2650-2699.json",
  "twentyfour-twelve-2700-2749.json",
  "twentyfour-twelve-2750-2799.json",
  "twentyfour-twelve-2800-2847.json"
];
const cap = Math.floor((cutoff[0]*13**3-1)/cutoff[1]);

function tripleCount(row) {
  const sums = new Set();
  for (let i=0;i<row.length;i++) for (let j=0;j<=i;j++) for(let k=0;k<=j;k++) {
    const sum = row[i]+row[j]+row[k];
    if (sums.has(sum)) return null;
    sums.add(sum);
  }
  return sums.size;
}
function above(a,b) { return a[0]*b[1]>=b[0]*a[1]; }
const required=[];
for (let x=prefix.at(-1)+1;x<=cap;x++) if (tripleCount([...prefix,x])!==null) required.push(x);
const rows=new Map();
let allNodes=0, allRecorded=0;
function add(x,nodes,base,final,name) {
  assert(above(base,final) && above(final,cutoff),name);
  assert(Number.isSafeInteger(nodes) && nodes>0,name);
  allNodes+=nodes;
  allRecorded++;
  if (x>cap) return;
  assert(!rows.has(x),'duplicate branch '+x);
  rows.set(x,{nodes,name});
}
for (const name of shards) {
  const s=read(name);
  assert.deepEqual(s.root,prefix);
  assert.equal(s.target,24);
  assert.deepEqual(s.eligible,s.rows.map(r=>r.x));
  for (const r of s.rows) {
    if (r.winner) {
      assert.deepEqual(r.winner.slice(0,13),[...prefix,r.x]);
      assert.equal(r.winner.length,24);
      assert.equal(tripleCount(r.winner),2600);
      assert(r.winner.every((v,i)=>v*r.cap[1]<=r.cap[0]*(i+1)**3));
      assert(r.winner.some((v,i)=>v*r.cap[1]===r.cap[0]*(i+1)**3));
    }
    add(r.x,r.nodes,r.initial,r.cap,name);
  }
}
for (const x of [1517,1527,1666]) {
  const name='rank24-root12-x'+x+'-15836-12167.json',s=read(name);
  assert.deepEqual(s.seed,[...prefix,x]);
  assert.equal(s.target,24);
  add(x,s.nodes,s.cutoff,s.price,name);
}
const old=read('twentyfour-15836-independent-13.json');
assert.deepEqual(old.prefix,[...prefix,1540]);
assert.equal(old.n,24); assert.equal(old.strictCompletions,0); assert.equal(old.strictFrontier.at(-1),0);
add(1540,old.nodes,[old.numerator,old.denominator],[old.numerator,old.denominator],'positive-census');
assert.deepEqual([...rows.keys()].sort((a,b)=>a-b),required);
const upper=read('rank24-3411-x1810-independent.json'),winner=upper.witness;
assert.deepEqual(winner.slice(0,12),prefix); assert.equal(winner.length,24);
assert(winner.every((v,i)=>Number.isSafeInteger(v)&&v>=0&&(i===0||v>winner[i-1])));
assert.equal(tripleCount(winner),2600);
const tight=[];
winner.forEach((v,i)=>{
  assert(v*cutoff[1]<=cutoff[0]*(i+1)**3);
  if (v*cutoff[1]===cutoff[0]*(i+1)**3) tight.push(i+1);
});
assert.deepEqual(tight,[22]);
const nodes=[...rows.values()].reduce((s,r)=>s+r.nodes,0);
assert.deepEqual([cap,required.length,nodes,allRecorded,allNodes],[2815,429,703948190,457,711202575]);
console.log(JSON.stringify({prefix,price:cutoff,tight,cap,required_children:required.length,
  subtree_nodes:nodes,all_recorded_children:allRecorded,all_recorded_nodes:allNodes,
  distinct_triple_sums:2600,witness:winner},null,2));
