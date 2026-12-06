"use strict";
const fs=require("node:fs"),zlib=require("node:zlib"),path=require("node:path");
const {verifyShard}=require("./verify-prefix-shard");
function decode(name){return JSON.parse(zlib.gunzipSync(fs.readFileSync(name)));}
function check(collection){
  if(collection.version!==1||!Array.isArray(collection.first)||!Array.isArray(collection.second))throw Error("collection");
  const keys=new Set(),allowed=new Set();
  for(const d of collection.first)for(const e of collection.second)if(d!==e)allowed.add(d+","+e);
  const rows=[];
  let strict=0n,identity=0n;
  for(const packet of collection.packets){
    const k=packet.fixedPrefix&&packet.fixedPrefix.join(",");
    if(packet.n!==collection.n||!allowed.has(k)||keys.has(k))throw Error("unexpected or duplicate prefix "+k);
    keys.add(k);
    const checked=verifyShard(packet);
    if(checked.open!=="0")throw Error("unresolved prefix "+k);
    strict+=BigInt(checked.strict);identity+=BigInt(checked.identity);
    rows.push({prefix:packet.fixedPrefix,leaves:checked.leaves,exact:packet.cuts.filter(x=>x.exact).length,identity:checked.identity});
  }
  if(keys.size!==allowed.size)throw Error("incomplete second-label panel");
  const total=Array.from({length:collection.n-3},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n)*BigInt(keys.size);
  if(strict+identity!==total)throw Error("incorrect total");
  return {n:collection.n,first:collection.first,second:collection.second,permutations:String(total),strict:String(strict),identity:String(identity),rows,originalRootVerdict:null};
}
function pack(folder,filename,n,first,second){
 const packets=[];
 for(const d of first)for(const e of second)if(d!==e)packets.push(decode(path.join(folder,"prefix-"+d+"-"+e+".json.gz")));
 const collection={version:1,n,first,second,packets};
 const result=check(collection);
 fs.writeFileSync(filename,zlib.gzipSync(Buffer.from(JSON.stringify(collection)+"\n"),{level:9}));
 return result;
}
module.exports={pack,check};
if(require.main===module){
 const [mode,file,...args]=process.argv.slice(2);
 if(mode==="replay")console.log(JSON.stringify(check(decode(file)),null,2));
 else if(mode==="pack"){const [folder,n,fspec,sspec]=args;console.log(JSON.stringify(pack(folder,file,Number(n),fspec.split(",").map(Number),sspec.split(",").map(Number)),null,2));}
 else throw Error("use pack or replay");
}
