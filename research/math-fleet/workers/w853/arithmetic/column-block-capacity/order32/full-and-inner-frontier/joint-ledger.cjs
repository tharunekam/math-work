"use strict";
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib"),assert=require("node:assert/strict");
const read=file=>fs.readFileSync(path.join(__dirname,file),"utf8");
const unpack=file=>JSON.parse(zlib.gunzipSync(Buffer.from(read(file),"base64")));
const base=require("./strict-frontier.json"),stock=require("./loader")(require("./stock-inputs.json"));
const factorial=[1n];for(let j=1;j<=31;j++)factorial.push(factorial[j-1]*BigInt(j));
let strict=0n,equality=0n;const tree={},partial=[];
function add(prefix,s,e,o){
 const mass=factorial[31-prefix.length];assert.equal(s+e+o,mass);
 let node=tree;const seen=new Set();
 for(const d of prefix){assert(Number.isInteger(d)&&d>=1&&d<=31&&!seen.has(d)&&!node.end);seen.add(d);node=node[d]||(node[d]={});}
 assert.equal(Object.keys(node).length,0);node.end=true;strict+=s;equality+=e;if(o)partial.push({prefix,open:String(o)});
}
function full(prefix){add(prefix,factorial[31-prefix.length],0n,0n);}
for(let d=14;d<=31;d++)full([d]);
for(const file of base.parcels){const rows=unpack(file);for(const z of Array.isArray(rows)?rows:[rows])full(z.p.fixedPrefix||[z.p.first]);}
const en=stock.get("./prefix-minimum-energy").minimumEnergy;
for(const d of base.energyOnly){for(let k=1;k<=31;k++)if(k!==d){const a=Array(32).fill(0);a[d]=1;a[k]=2;if(en(a)>=186)full([d,k]);}}
for(const d of base.screens)for(const z of JSON.parse(read("screen-"+d+".json")).entries)if(z.type!=="open")full(z.prefix);
assert.equal(String(strict),base.strict);assert.equal(String(factorial[31]-strict),base.remaining);
for(const start of [[1,2],[2,1]])for(let d=3;d<=31;d++){const p=start.concat(d),a=Array(32).fill(0);p.forEach((v,i)=>a[v]=i+1);if(en(a)>=186)full(p);}
const recipeRecords=require("./recipe-receipts.json");
for(const z of recipeRecords)add(z.prefix,BigInt(z.verdict.strict),BigInt(z.verdict.identity),BigInt(z.verdict.open));
for(const file of require("./inner-index.json")){const z=unpack(file);add(z.prefix,BigInt(z.r.strict),BigInt(z.r.identity),BigInt(z.r.open));}
const missing=[];function descend(prefix,node){if(node.end)return;
 for(let d=1;d<=31;d++)if(!prefix.includes(d)){const p=prefix.concat(d);if(node[d])descend(p,node[d]);else missing.push(p);}}
descend([],tree);const missingMass=missing.reduce((s,p)=>s+factorial[31-p.length],0n);
const partialMass=partial.reduce((s,z)=>s+BigInt(z.open),0n);
assert.equal(missingMass+partialMass,factorial[31]-strict-equality);
const result={n:32,strict:String(strict),identity:String(equality),open:String(missingMass+partialMass),missing,partial};
console.log(JSON.stringify(result));
module.exports=result;
