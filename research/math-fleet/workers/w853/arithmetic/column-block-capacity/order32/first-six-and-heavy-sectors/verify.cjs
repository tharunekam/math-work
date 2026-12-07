"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const m=require("./manifest.json"),base=require("./base-low-receipt.json");
const stock=require("./loader")(require("./stock-inputs.json")),counter=require("./low-counter").lowCounter(32,184);
const en=stock.get("./prefix-minimum-energy").minimumEnergy;
const fact=[1n]; for(let j=1;j<=31;j++)fact.push(BigInt(j)*fact[j-1]);
const groups=[],firstOpen=Array(32).fill(0n);
for(const prefix of base.factorialFrontier.missing)firstOpen[prefix[0]]+=fact[31-prefix.length];
for(const z of base.factorialFrontier.partial)firstOpen[z.prefix[0]]+=BigInt(z.open);
let newGross=0n,newLow=0n;
function add(p){
 assert(base.factorialFrontier.missing.some(q=>q.length<=p.length&&q.every((d,i)=>d===p[i])),"outside open family");
 for(const q of groups){const k=Math.min(p.length,q.length);assert.notDeepEqual(p.slice(0,k),q.slice(0,k));}
 groups.push(p);const mass=fact[31-p.length];firstOpen[p[0]]-=mass;newGross+=mass;newLow+=counter.prefix(p);
}
for(const row of m.rows){
 const z=JSON.parse(zlib.gunzipSync(Buffer.from(read(row.file),"base64")));
 assert.equal(z.p.n,32);const p=z.p.fixedPrefix||[z.p.first];assert.deepEqual(p,row.prefix);
 const r=stock.check(z.p);assert.deepEqual(r,z.r);
 assert.equal(r.identity,"0");assert.equal(r.open,"0");assert.equal(BigInt(r.strict),fact[31-p.length]);add(p);
}
for(const pre of [[1,3],[3,1]])for(let d=17;d<=31;d++){
 const p=pre.concat(d),f=Array(32).fill(0);p.forEach((x,i)=>f[x]=i+1);assert(en(f)>=186);add(p);}
const remaining=BigInt(base.lowFrontier.unresolvedLow)-newLow;
const allStrict=fact[31]-remaining-BigInt(base.factorialFrontier.identity);
const result={n:32,base:m.base,additionalWholePrefixes:groups.length,additionalGross:String(newGross),
 additionalLow:String(newLow),unresolvedLow:String(remaining),lowStrict:String(BigInt(base.lowFrontier.coveredStrictLow)+newLow),
 identity:base.factorialFrontier.identity,allStrict:String(allStrict),wholeStrictFirstDistances:firstOpen.flatMap((v,i)=>i&&v===0n?[i]:[])};
assert.deepEqual(result,m.result); console.log(JSON.stringify(result));
