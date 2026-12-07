"use strict";
const fs=require("node:fs"),crypto=require("node:crypto"),assert=require("node:assert/strict");
const base="./prior/prior/prior/prior",F=require(base+"/core/stock-inputs.json"),loader=require(base+"/core/loader"),crit=require(base+"/core/budget-gibbs"),price=require(base+"/core/energy-score"),gzip=require("./deterministic-gzip");
const records=require("./packets.json"),which=process.argv[2],row=records.find(r=>r.prefix.join(",")===which);assert(row,"pass one packet prefix, comma-separated");
const m=JSON.parse(fs.readFileSync(__dirname+"/"+row.receiptFile,"utf8")),stock=loader(F);
const oldLoop="for(let d=1;d<n;d++)if(!placed[d]",newLoop="for(let d=n-1;d>=1;d--)if(!placed[d]";assert(F["prefix-search.js"].includes(oldLoop));F["prefix-search.js"]=F["prefix-search.js"].replace(oldLoop,newLoop);
const quick=loader({...F,"four-block-certificate.js":fs.readFileSync(__dirname+"/four-block-fast.js","utf8")});
const banks={swap12:require(base+"/endpoints37/bank-swap12.json"),swap23:require(base+"/core/bank-swap23.json"),cycle:require(base+"/core/bank-cycle.json")};let z;
if(m.banks.length){const refs=m.banks.map(k=>banks[k]),q=crit.kernel(quick,price,refs),p=crit.generator(stock,quick,F["prefix-search.js"],q)(row.prefix,m.budget),r=q.check(p);
 assert.deepEqual(crit.kernel(stock,price,refs).check(p),r);z={n:32,prefix:row.prefix,referenceInners:refs.map(x=>x.inner),p,r};
}else{const p=quick.search(32,row.prefix[0],m.budget,31,row.prefix,stock.energy),r=quick.check(p);assert.deepEqual(stock.check(p),r);const nat=stock.get("./natural-normalized-21-169.json").rows.find(x=>x.order===32).permanent;z={n:32,naturalPermanent:nat,p,r};}
const raw=gzip.base64(gzip.encode(JSON.stringify(z)+"\n"))+"\n",sha=crypto.createHash("sha1").update("blob "+Buffer.byteLength(raw)+"\0").update(raw).digest("hex");assert.equal(sha,row.archive);assert.equal(raw,fs.readFileSync(__dirname+"/"+row.file,"utf8"));console.log(JSON.stringify({prefix:row.prefix,sha,leaves:z.r.leaves,profiles:z.r.references}));