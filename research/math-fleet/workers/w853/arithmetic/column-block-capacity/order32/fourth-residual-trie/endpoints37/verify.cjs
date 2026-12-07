"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),zlib=require("node:zlib");
const api=require("./loader")(require("./stock-inputs.json")),first=require("./all-first-minors").allFirstMinors;
const refs={natural:require("./bank-natural.json"),swap12:require("./bank-swap12.json")};
const open=new Map();
for(const [k,file] of [["natural","base-123.b64"],["swap12","base-213.b64"]]){
 const z=JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(__dirname+"/"+file,"utf8"),"base64")));open.set(k,new Set(z.p.open.filter(w=>w.length===31).map(w=>w.join(","))));assert.deepEqual(first(32,refs[k].inner),refs[k]);
}
const {pairBound}=require("./pair-price"),lg=api.get("./tangent").logBounds,sm=api.get("./sparse-inner-minors").minorWithOmissions,natural=refs.natural.permanent;
const cache=new Map(),seen=new Set();
const rows=require("./rescues.json");for(const r of rows){const w=r.prefix,key=w.join(",");assert(!seen.has(key)&&open.get(r.basis).has(key));seen.add(key);assert.equal(w.length,31);
 const f=Array(32).fill(0);w.forEach((d,i)=>f[d]=i+1);assert.deepEqual(f,r.profile);
 function minor(n,inner,rs,cs){const mir=v=>[31-v[1],31-v[0]],keys=[[rs,cs],[cs,rs],[mir(rs),mir(cs)],[mir(cs),mir(rs)]].map(z=>JSON.stringify(z));const k=inner.join(",")+":"+keys.sort()[0];if(!cache.has(k))cache.set(k,sm(n,inner,rs,cs));return cache.get(k);}
 const q=pairBound({reference:refs[r.basis],profile:f,natural,boxes:r.boxes,logBounds:lg,minor,rationalOnly:true});assert.equal(q.initial,r.initial);assert.equal(q.score,r.pinskerScore);assert(BigInt(q.initial)<0n&&q.strict&&r.strict);
}
assert.equal(rows.length,37);assert.equal(open.get("natural").size,25);assert.equal(open.get("swap12").size,12);for(const w of open.values())for(const k of w)assert(seen.has(k));
console.log(JSON.stringify({n:32,strict:rows.length,boxes:rows.reduce((s,x)=>s+x.boxes.length,0),exactDoubleMinors:cache.size}));