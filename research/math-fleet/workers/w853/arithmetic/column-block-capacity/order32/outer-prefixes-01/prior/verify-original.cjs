"use strict";
const fs=require("node:fs"),zlib=require("node:zlib"),crypto=require("node:crypto"),assert=require("node:assert/strict"),rows=require("./packets.json"),base="./prior/prior/prior";
const A=require(base+"/core/loader")(require(base+"/core/stock-inputs.json")),C=require(base+"/core/budget-gibbs"),E=require(base+"/core/energy-score");
const banks=[require(base+"/endpoints37/bank-swap12.json"),require(base+"/core/bank-swap23.json"),require(base+"/core/bank-cycle.json")],cache=new Map();
const P=A.get("./natural-normalized-21-169.json").rows.find(r=>r.order===32).permanent,block=A.get("./four-block-certificate");
function source(name,id){const data=fs.readFileSync(__dirname+"/"+name),sha=crypto.createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex");assert.equal(sha,id);return data.toString("utf8");}
let seen=0,leaves=0,profiles=0,terminals=0;
for(const r of rows){if(process.argv[2]&&r.prefix.join(",")!==process.argv[2])continue;
 const raw=source(r.file,r.archive),z=JSON.parse(zlib.gunzipSync(Buffer.from(raw,"base64")));const dir=r.file.includes("/")?r.file.slice(0,r.file.lastIndexOf("/")+1):"",file=dir+(dir?"receipt-"+r.prefix.join("-")+".json":"edge-receipt.json");
 const old=JSON.parse(source(file,r.receipt));assert.equal(old.archive,r.archive);assert.deepEqual(old.prefix,r.prefix);assert.deepEqual(z.p.fixedPrefix,r.prefix);assert.equal(z.p.n,32);assert.equal(z.p.analyticEnergy,"reflection-scale-panel");
 const names=JSON.stringify(z.referenceInners||[]);let out;if(z.referenceInners){if(!cache.has(names)){const list=z.referenceInners.map(x=>banks.find(b=>JSON.stringify(b.inner)===JSON.stringify(x)));assert(list.every(Boolean));cache.set(names,C.kernel(A,E,list));}out=cache.get(names).check(z.p);}else out=A.check(z.p);
 assert.deepEqual(out,z.r);assert.equal(out.identity,"0");for(const k of Object.keys(out))assert.deepEqual(old[k],out[k]);
 let fact=1n;for(let i=2;i<=31-r.prefix.length;i++)fact*=BigInt(i);assert.equal(BigInt(out.strict)+BigInt(out.open),fact);assert.equal(BigInt(out.open),BigInt(z.p.open.length));
 for(const w of z.p.open){assert.equal(w.length,31);const f=Array(32).fill(0);w.forEach((d,i)=>f[d]=i+1);const g=block.tangent(f,block.columnWeights(f),[8,5,3,3,5,8],P);assert(g.status==="bound"&&g.base[0]>g.base[1]);terminals++;}
 seen++;leaves+=out.leaves;profiles+=out.references;
}
assert(seen>0);console.log(JSON.stringify({n:32,originalInputs:"315a7a421caf544a8a246dc639946009c7fdab19",packets:seen,leaves,profiles,sixBlockTerminals:terminals}));