"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const input=require("./stock-inputs.json");input["energy-dual-check.js"]=fs.readFileSync(path.join(__dirname,"energy-dual-check.js"),"utf8");
const api=require("./loader")(input);const en=api.get("./prefix-minimum-energy").minimumEnergy,check=api.get("./energy-dual-check").check;
let statuses={high:0,dual:0,open:0};const seen=new Set();
for(let d=1;d<=6;d++){
 const v=require("./screen-"+d+".json");assert.equal(v.n,32);assert.equal(v.threshold,186);assert.deepEqual(v.firstDistances,[d]);
 for(const e of v.entries){const [s,t]=e.prefix;assert(s===d&&Number.isInteger(t)&&t>=1&&t<=31&&s!==t&&e.prefix.length===2);
  assert(!seen.has(s+","+t));seen.add(s+","+t);
  const f=Array(32).fill(0);f[s]=1;f[t]=2;const m=en(f);
  if(e.type==="high") {assert.equal(m,e.emin);assert(m>=186);}
  else if(e.type==="dual"){assert.deepEqual(e.prefix,e.proof.prefix);assert.deepEqual(check(e.proof),e.receipt);}
  else {assert.equal(e.type,"open");assert.equal(m,e.emin);assert(m<186);}
  statuses[e.type]++;
 }
}
assert.equal(seen.size,180);assert.deepEqual(statuses,{high:102,dual:7,open:71});
console.log(JSON.stringify({n:32,first:[1,6],secondCylinders:180,statuses}));
