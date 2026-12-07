"use strict";
const fs=require("node:fs"),zlib=require("node:zlib"),assert=require("node:assert/strict");
const root="./energy-two/previous",spec=require(root+"/manifest.json"),prior=require(root+"/original-frontier.json"),pts=require(root+"/endpoints37/rescues.json");
const api=require(root+"/core/loader")(require(root+"/core/stock-inputs.json")),a=api.get("./four-block-certificate");
const P=api.get("./natural-normalized-21-169.json").rows.find(x=>x.order===32).permanent;
const original=prior.factorialFrontier.missing.slice();for(const name of ["base-123.b64","base-213.b64"]){const z=JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(__dirname+"/energy-two/previous/endpoints37/"+name,"utf8"),"base64")));original.push(...z.p.open);}
const closed=[[6,1],[1,3],[3,1],...spec.rows.map(r=>r.prefix),...pts.map(r=>r.prefix),...spec.cylinders];
const contains=(p,w)=>p.every((v,i)=>w[i]===v),records=require("./records.json"),by=new Map(records.map(r=>[r.pair.join(","),r]));
assert.equal(by.size,records.length);let total=0,checked=0,least=null;
for(let i=1;i<31;i++)for(let j=i+2;j<31;j++){total++;const f=Array.from({length:32},(_,k)=>k);for(const d of [i,j])[f[d],f[d+1]]=[f[d+1],f[d]];
 const word=f.slice(1);if(!original.some(p=>contains(p,word))||closed.some(p=>contains(p,word)))continue;
 const r=by.get([i,j].join(","));assert(r);assert(r.groups.every(k=>Number.isInteger(k)&&k>0));assert.equal(r.groups.reduce((a,b)=>a+b,0),32);
 const q=a.tangent(f,a.columnWeights(f),r.groups,P);assert.equal(q.status,"bound");const v=q.base[0]*1000000000000n/q.base[1];assert.equal(String(v),r.lower);assert(v>1000000000000n);if(least===null||v<least)least=v;checked++;}
assert.equal(total,406);assert.equal(checked,121);assert.equal(checked,by.size);console.log(JSON.stringify({n:32,E:4,strict:total,oldOpenReplayed:checked,leastMarginTrillionths:String(least-1000000000000n)}));