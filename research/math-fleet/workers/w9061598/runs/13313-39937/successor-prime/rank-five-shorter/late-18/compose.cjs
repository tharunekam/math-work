"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const here=__dirname,base=path.resolve(here,"../.."),read=f=>JSON.parse(fs.readFileSync(f,"utf8"));
const main=read(path.join(here,"trace-plan.json")),registry=read(path.join(here,"trace-references.json"));
const priorPools={"six-589":read(path.join(base,"rank-six-shorter/short-geometry.json")).pool,
 "six-524":read(path.join(base,"rank-six-34-directed/extended-geometry.json")).pool,
 "six-387":read(path.join(base,"rank-six-spare35-geometry.json")).pool,
 "five-462":read(path.join(base,"rank-five-18-spare/trace-plan.json")).pool};
const src=fs.readFileSync(path.join(base,"rank-five-18-spare/trace.cjs"),"utf8");
const {exponent,run}=Function(src.slice(src.indexOf("function gcd"),src.indexOf("function context"))+";return {exponent,run}")();
const C=BigInt(main.C),E=exponent(C,main.pool,true),cache=new Map(),ratio={};
for(const [name,pool]of Object.entries(priorPools)){const old=exponent(C,pool,true);if(E%old)throw Error("incompatible base");
 ratio[name]=E/old;if(ratio[name].toString(2).length!==main.recipes[name].ratioBits)throw Error("wrong exponent");}
function fetch(q){
 const d=String(q),ref=registry[d];if(!ref)throw Error("no verified source residue for "+d);
 if(!cache.has(ref.path))cache.set(ref.path,read(path.join(base,ref.path)));
 const v=cache.get(ref.path),rows=Array.isArray(v)?v:v.rows||v.composed||[v],row=rows.find(x=>String(x.prime)===d);
 if(!row||ref.kind!==main.sources[d]||crypto.createHash("sha256").update(JSON.stringify([d,row.trace,row.residue,row.gcd])).digest("hex")!==ref.rowSha256)
   throw Error("source residue changed");
 return run(C,d,ratio[ref.kind],row,ref.kind);
}
module.exports={fetch};
if(require.main===module)console.log(JSON.stringify(process.argv.slice(2).map(fetch),null,2));
