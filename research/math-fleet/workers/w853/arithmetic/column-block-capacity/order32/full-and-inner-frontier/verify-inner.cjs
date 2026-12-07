"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib");
const stock=require("./loader")(require("./stock-inputs.json")),oracles=require("./energy-score");
const k=require("./budget-gibbs").kernel(stock,oracles,[require("./swap12.json"),require("./swap23.json")]);
const seen=[];let positive=0n,equal=0n,pending=0n,leaves=0,gained=0n;
for(const file of require("./inner-index.json")){
 const data=zlib.gunzipSync(Buffer.from(fs.readFileSync(path.join(__dirname,file),"utf8"),"base64"));
 const z=JSON.parse(data),p=z.p,f=p.fixedPrefix||[p.first];assert.equal(p.n,32);assert.deepEqual(z.prefix,f);
 for(const g of seen){const t=Math.min(g.length,f.length);assert.notDeepEqual(g.slice(0,t),f.slice(0,t));}seen.push(f);
 const r=k.check(p);assert.deepEqual(r,z.r);let mass=1n;for(let j=2;j<=31-f.length;j++)mass*=BigInt(j);
 assert.equal(BigInt(r.strict)+BigInt(r.open)+BigInt(r.identity),mass);
 positive+=BigInt(r.strict);equal+=BigInt(r.identity);pending+=BigInt(r.open);leaves+=r.budgetLeaves;gained+=BigInt(r.budgetStrict);
}
console.log(JSON.stringify({n:32,prefixes:seen.length,strict:String(positive),identity:String(equal),pending:String(pending),budgetLeaves:leaves,budgetStrict:String(gained)}));
