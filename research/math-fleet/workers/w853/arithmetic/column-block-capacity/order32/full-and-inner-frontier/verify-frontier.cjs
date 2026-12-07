"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib");
const file=name=>fs.readFileSync(path.join(__dirname,name),"utf8"), stock=require("./loader")(require("./stock-inputs.json"));
const P=stock.get("./natural-normalized-21-169.json").rows.find(x=>x.order===32).permanent;
const facts=[1n];for(let k=1;k<=31;k++)facts.push(BigInt(k)*facts[k-1]);
const trie={};let total=0n;
function add(p){let node=trie;for(const v of p){assert(!node.end,"overlapping strict cylinders");node=node[v]||(node[v]={});}
 assert.equal(Object.keys(node).length,0,"duplicate or nested strict cylinder");node.end=true;total+=facts[31-p.length];}
function check(z){
 const p=z.p,pre=p.fixedPrefix||[p.first];assert.equal(p.n,32);assert.equal(z.naturalPermanent,P);
 assert.equal(p.analyticEnergy,"reflection-scale-panel");const r=stock.check(p);assert.deepEqual(r,z.r);
 const pending=new Set(p.open.map(w=>w.join(",")));
 for(const end of z.ends){assert.equal(end.prefix.length,31);assert(pending.delete(end.prefix.join(",")));
  const f=Array(32).fill(0);end.prefix.forEach((d,i)=>f[d]=i+1);
  const q=stock.get("./four-block-certificate").tangent(f,end.weights,end.groups,P);
  assert.equal(q.status,"bound");assert(q.base[0]>q.base[1]);assert.equal(String(1000000000000n*q.base[0]/q.base[1]-1000000000000n),end.excessTrillionths);}
 const c={prefix:pre,leaves:r.leaves,strict:String(BigInt(r.strict)+BigInt(z.ends.length)),identity:r.identity,open:String(BigInt(r.open)-BigInt(z.ends.length))};
 assert.deepEqual(c,z.certified);assert.equal(c.open,"0");assert.equal(c.identity,"0");assert.equal(BigInt(c.strict),facts[31-pre.length]);add(pre);
}
const refs=require("./strict-frontier.json");
require("./verify32.cjs");
for(let d=14;d<=31;d++)add([d]);
for(const name of refs.parcels){const z=JSON.parse(zlib.gunzipSync(Buffer.from(file(name),"base64")));for(const row of Array.isArray(z)?z:[z])check(row);}
const minEnergy=stock.get("./prefix-minimum-energy").minimumEnergy;
for(const d of refs.energyOnly){for(let e=1;e<=31;e++){if(d===e)continue;const f=Array(32).fill(0);f[d]=1;f[e]=2;if(minEnergy(f)>=186)add([d,e]);}}
if(refs.screens.length){const f={...require("./stock-inputs.json"),"energy-dual-check.js":file("energy-dual-check.js")},verify=require("./loader")(f).get("./energy-dual-check").check;
 for(const d of refs.screens){const data=require("./screen-"+d+".json");for(const w of data.entries){if(w.type==="open")continue;
   const [i,j]=w.prefix;assert(i===d&&Number.isInteger(j)&&j>=1&&j<=31&&i!==j);const a=Array(32).fill(0);a[i]=1;a[j]=2;
   if(w.type==="dual"){assert.deepEqual(w.proof.prefix,w.prefix);assert.deepEqual(verify(w.proof),w.receipt);}
   else {assert.equal(w.type,"high");assert(minEnergy(a)>=186);}
   add(w.prefix);}}}
assert.equal(String(total),refs.strict);assert.equal(String(facts[31]-total),refs.remaining);
console.log(JSON.stringify({n:32,strict:String(total),remaining:String(facts[31]-total),all:String(facts[31])}));
