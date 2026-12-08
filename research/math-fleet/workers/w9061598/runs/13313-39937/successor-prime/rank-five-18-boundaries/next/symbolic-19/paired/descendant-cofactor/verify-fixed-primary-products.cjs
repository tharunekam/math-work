"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const read = name => JSON.parse(fs.readFileSync(path.join(__dirname,name)));
const descendants = read("../intervals.json").filter(x => x.kind === "descendant");
const residue = x => BigInt(x.m) * (BigInt(x.j) - 1n) - 1n;
assert.equal(descendants.length,394);
assert.equal(descendants.filter(x=>residue(x)%128n===1n).length,0);
const candidates = descendants.filter(x=>residue(x)%16n===1n);
assert.equal(candidates.length,13);
const blocks = read("fixed-primary-ranges.json");
const key = (j,d) => j+"/"+d;
const union = rows => {
  const m = new Map();
  for (const z of rows) {
    const k=key(z.j,z.m);
    if (!m.has(k)) m.set(k,[]);
    m.get(k).push([BigInt(z.lo ?? z.low),BigInt(z.hi ?? z.high)]);
  }
  const out=[];
  for (const [k,v] of m) {
    v.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
    const intervals=[];
    for (const [lo,hi] of v) {
      const last=intervals.at(-1);
      if(last && lo<=last[1]+1n) { if(hi>last[1])last[1]=hi; }
      else intervals.push([lo,hi]);
    }
    out.push([k,intervals]);
  }
  return out.sort((a,b)=>a[0].localeCompare(b[0]));
};
assert.deepEqual(union(candidates),union(blocks));
assert.equal(blocks.length,10);
let total=0;
const last = process.argv.includes("--full");
const compute = require("./fixed-primary-block-product.cjs").check;
for(const [i,z] of blocks.entries()){
  const r=read("fixed-primary-product-"+String(i).padStart(2,"0")+".json");
  for(const field of ["j","m","low","high","count"]) assert.equal(r[field],z[field]);
  assert.equal(BigInt(z.high)-BigInt(z.low)+1n,BigInt(z.count));
  assert.equal(r.actualCount,z.count);
  assert.equal(r.gcd,"1");
  let x=BigInt(r.residue),y=(1238926361552897n**8n+1n)/2n;
  while(y)[x,y]=[y,x%y];
  assert.equal(x,1n);
  assert.equal(r.blocks*r.block+r.tail,r.actualCount);
  if(last)assert.deepEqual(compute(i,r.block),r);
  total+=z.count;
}
assert.equal(total,52206056540);
console.log("394 descendant residue checks, 13 exceptional input intervals, 10 exact unions, "+
            total+" values, every full product coprime");
