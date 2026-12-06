"use strict";
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib"),crypto=require("node:crypto");
// Assemble all second distances for a first distance. verify-order.js replays the
// assembled packet without relying on this manifest or its local receipts.
function assemble(n,first,root,entries){
 const selected=entries.filter(x=>x.first===first).sort((a,b)=>a.second-b.second);
 const expected=Array.from({length:n-1},(_,i)=>i+1).filter(i=>i!==first);
 if(JSON.stringify(selected.map(v=>v.second))!==JSON.stringify(expected))throw Error("incomplete second-distance list");
 const out={n,first,groups:null,profiles:[],cuts:[],open:[]};let exceptions=0,min=null,strict=0n,identity=0n;
 for(const item of selected){
  if(item.name!==first+"-"+item.second+".json.gz")throw Error("packet name");
  const bytes=zlib.gunzipSync(fs.readFileSync(path.join(root,item.name)));
  if(crypto.createHash("sha256").update(bytes).digest("hex")!==item.sha256)throw Error("input digest");
  const p=JSON.parse(bytes),v=item.receipt;
  if(p.n!==n||p.first!==first||JSON.stringify(p.fixedPrefix)!==JSON.stringify([first,item.second])||p.open.length||v.open!=="0")throw Error("input prefix");
  if(out.groups===null)out.groups=p.groups;
  if(JSON.stringify(out.groups)!==JSON.stringify(p.groups))throw Error("column groups differ");
  const offset=out.profiles.length;out.profiles.push(...p.profiles);
  for(const c of p.cuts){
   if(c.prefix[0]!==first||c.prefix[1]!==item.second)throw Error("overlap");
   out.cuts.push(c.index===undefined?c:{...c,index:offset+c.index});
  }
  strict+=BigInt(v.strict);identity+=BigInt(v.identity);exceptions+=item.exceptions;
  if(v.leastBlockLogLowerTrillionths!==null){const a=BigInt(v.leastBlockLogLowerTrillionths);if(min===null||a<min)min=a;}
 }
 const bytes=Buffer.from(JSON.stringify(out)+"\n");
 const sha256=crypto.createHash("sha256").update(bytes).digest("hex");
 const receipt={n,first,leaves:out.cuts.length,strict:String(strict),identity:String(identity),open:"0",references:out.profiles.length,leastBlockLogLowerTrillionths:min===null?null:String(min)};
 return {packed:zlib.gzipSync(bytes),sha256,receipt,exceptions};
}
module.exports={assemble};
