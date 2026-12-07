"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const directory = __dirname;
const inputs = require("./stock-inputs.json");
inputs["energy-dual-check.js"] = fs.readFileSync(path.join(directory,"energy-dual-check.js"), "utf8");
const stock = require("./loader.js")(inputs);
const checker = stock.get("./energy-dual-check");
const threshold = stock.energy.find(r => r.n === 30).finalThreshold;
assert.equal(threshold, 164);
function factorial(k) { let x = 1n; for (let i=2;i<=k;i++) x *= BigInt(i); return x; }
function minimumEnergy(p) {
  const free = Array.from({length:29},(_,i)=>i+1).filter(j=>!p.includes(j));
  return [...p,...free].reduce((s,d,i)=>s+(d-1-i)**2,0);
}
function verify(row) {
  const root=row.root, witnesses=row.witnesses;
  assert.equal(root.length,2);
  assert.equal(new Set(root).size,2);
  assert(root.every(x=>Number.isInteger(x)&&x>=1&&x<=29));
  const leaves=new Map(), ancestors=new Set();
  for (const w of witnesses) {
    const key=w.prefix.join(",");
    assert(w.prefix.length>=2 && w.prefix.slice(0,2).join(",")===root.join(","));
    assert(!leaves.has(key));
    leaves.set(key,w);
    for (let j=2;j<w.prefix.length;j++) ancestors.add(w.prefix.slice(0,j).join(","));
  }
  let high=0,dual=0,minMargin=null,mass=0n, edges=0;
  function walk(p) {
    const key=p.join(",");
    if (minimumEnergy(p)>=threshold) {
      high++; mass+=factorial(29-p.length); return;
    }
    const w=leaves.get(key);
    if (w) {
      const r=checker.check(w); assert.equal(r.n,30); assert.equal(r.energy_threshold,threshold);
      assert.deepEqual(r.prefix,p); const m=BigInt(r.lower_hundred_millionths);
      assert(m>0n); if (minMargin===null||m<minMargin) minMargin=m;
      edges+=r.dual_inequalities; dual++; mass+=factorial(29-p.length); return;
    }
    assert(ancestors.has(key),"missing low-energy cylinder "+key);
    for(let j=1;j<=29;j++) if(!p.includes(j)) walk([...p,j]);
  }
  walk(root); assert.equal(mass,factorial(27)); assert.equal(dual,witnesses.length);
  return {root,dual,high,edges,minimumMargin:String(minMargin),strictPermutations:String(mass)};
}
function main() {
  const files=fs.readdirSync(directory).filter(s=>/^pair-[0-9]+-[0-9]+\.json$/.test(s)).sort();
  const roots=new Set(), receipts=files.map(name=>{
    const r=verify(JSON.parse(fs.readFileSync(path.join(directory,name),"utf8")));
    assert(!roots.has(r.root.join(","))); roots.add(r.root.join(",")); return r;
  });
  assert(files.length>0); const total=receipts.reduce((s,r)=>s+BigInt(r.strictPermutations),0n);
  console.log(JSON.stringify({order:30,threshold,receipts,strictPermutations:String(total)}));
}
module.exports={verify};
if(require.main===module) main();
