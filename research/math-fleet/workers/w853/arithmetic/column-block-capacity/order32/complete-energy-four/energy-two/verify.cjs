"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),zlib=require("node:zlib");
const root="./previous",spec=require(root+"/manifest.json"),prior=require(root+"/original-frontier.json"),ep=require(root+"/endpoints37/rescues.json"),loader=require(root+"/core/loader");
const api=loader(require(root+"/core/stock-inputs.json")),block=api.get("./four-block-certificate"),sparse=api.get("./sparse-inner-minors");
const P=api.get("./natural-normalized-21-169.json").rows.find(x=>x.order===32).permanent;
const old=prior.factorialFrontier.missing.slice();for(const file of ["base-123.b64","base-213.b64"]){const z=JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(__dirname+"/previous/endpoints37/"+file,"utf8"),"base64")));old.push(...z.p.open);}
const closed=[[6,1],[1,3],[3,1],...spec.rows.map(x=>x.prefix),...ep.map(x=>x.prefix),...spec.cylinders],contains=(p,w)=>p.every((v,i)=>w[i]===v);
const neighbors=[];for(let i=1;i<31;i++){const f=Array.from({length:32},(_,d)=>d);[f[i],f[i+1]]=[f[i+1],f[i]];const w=f.slice(1);if(old.some(p=>contains(p,w))&&!closed.some(p=>contains(p,w)))neighbors.push(i);}
assert.deepEqual(neighbors,[3,4,5,6]);
for(const i of neighbors){const r=require("./swap-"+i+".json"),f=Array.from({length:32},(_,d)=>d);[f[i],f[i+1]]=[f[i+1],f[i]];assert.equal(r.swap,i);assert.equal(r.natural,P);
 if(i===3){assert.deepEqual(r.inner,f.slice(0,5));const p=sparse.minor(32,r.inner);assert.equal(String(p),r.permanent);assert(p>BigInt(P));}
 else{const w=block.columnWeights(f);assert.deepEqual(w,r.weights);const z=block.tangent(f,w,r.groups,P);assert.equal(z.status,"bound");const lower=z.base[0]*1000000000000n/z.base[1];assert.equal(String(lower),r.lowerTrillionths);assert(lower>1000000000000n);}
}
console.log(JSON.stringify({n:32,squaredDisplacement:2,strict:30,equality:0,previouslyOpen:neighbors}));