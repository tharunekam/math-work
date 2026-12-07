"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib");
const inputs=require("./stock-inputs.json"), stock=require("./loader")(inputs);
const P=stock.get("./natural-normalized-21-169.json").rows.find(q=>q.order===32).permanent;
const index=require("./rows.json");let strict=0n,open=0n,identity=0n;const seen=[];
for(const [file,w] of Object.entries(index)){
 const z=JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(path.join(__dirname,file),"utf8"),"base64")));
 const prefix=z.p.fixedPrefix||[z.p.first];assert.deepEqual(prefix,w.prefix);
 for(const prev of seen){const k=Math.min(prev.length,prefix.length);assert.notDeepEqual(prev.slice(0,k),prefix.slice(0,k));}
 seen.push(prefix);assert.equal(z.n,32);assert.equal(z.p.n,32);assert.equal(z.p.analyticEnergy,"reflection-scale-panel");assert.equal(z.naturalPermanent,P);
 const r=stock.check(z.p);assert.deepEqual(r,z.r);
 const left=new Set(z.p.open.map(x=>x.join(",")));
 for(const end of z.ends){
  assert.equal(end.prefix.length,31);assert(left.delete(end.prefix.join(",")));
  const f=Array(32).fill(0);end.prefix.forEach((d,i)=>f[d]=i+1);
  const v=stock.get("./four-block-certificate").tangent(f,end.weights,end.groups,P);
  assert.equal(v.status,"bound");assert(v.base[0]>v.base[1]);assert.equal(String(1000000000000n*v.base[0]/v.base[1]-1000000000000n),end.excessTrillionths);
 }
 const computed={prefix,leaves:r.leaves,strict:String(BigInt(r.strict)+BigInt(z.ends.length)),identity:r.identity,open:String(BigInt(r.open)-BigInt(z.ends.length))};
 assert.deepEqual(computed,z.certified);assert.deepEqual(computed,w);
 let fact=1n;for(let i=1;i<=31-prefix.length;i++)fact*=BigInt(i);
 assert.equal(BigInt(w.strict)+BigInt(w.identity)+BigInt(w.open),fact);
 strict+=BigInt(w.strict);identity+=BigInt(w.identity);open+=BigInt(w.open);
}
console.log(JSON.stringify({n:32,parcels:seen.length,strict:String(strict),identity:String(identity),open:String(open)}));
