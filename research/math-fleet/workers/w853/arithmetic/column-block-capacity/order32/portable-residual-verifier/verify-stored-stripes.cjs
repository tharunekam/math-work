"use strict";
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib"),{shards,checkStripe,reconcile}=require("./profile-stripes");
const dir=path.resolve(process.argv[2]),prefix=process.argv[3],width=Number(process.argv[4]||64),spec=require(path.join(dir,"manifest.json")),row=spec.rows.find(x=>x.prefix.join(",")===prefix);
if(!row)throw Error("prefix absent from manifest");
const api=require(path.join(dir,"core/loader"))(require(path.join(dir,"core/stock-inputs.json"))),q=JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(path.join(dir,row.file),"utf8"),"base64")));
const paths={swap12:"endpoints37/bank-swap12.json",swap23:"core/bank-swap23.json",cycle:"core/bank-cycle.json"},refs=row.banks.map(k=>require(path.join(dir,paths[k])));
if(refs.length&&JSON.stringify(q.referenceInners)!==JSON.stringify(refs.map(x=>x.inner)))throw Error("bank identity");
const actual=refs.length?require(path.join(dir,"core/budget-gibbs")).kernel(api,require(path.join(dir,"core/energy-score")),refs):null;
const parts=shards(q.p,width),check=part=>checkStripe(q.p,part,api,p=>actual?actual.check(p):api.check(p));
if(process.argv[5]!==undefined){const i=Number(process.argv[5]);if(!Number.isInteger(i)||i<0||i>=parts.length)throw Error("invalid stripe");console.log(JSON.stringify(check(parts[i])));}
else console.log(JSON.stringify(reconcile(q.p,q.r,parts.map(check),width)));