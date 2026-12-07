"use strict";
const fs=require("node:fs"),path=require("node:path");
const {loadGlobalModel,addGlobalBounds}=require("./verify-global-census.js");
const {globalProjection}=require("./replay-global-triple-projections.js");
const {addHighScreens}=require("./verify-screened-census.js");
const {verifyBudgetRow}=require("./replay-all-budgets.js");
function canonicalPack(pack){
 const copy=JSON.parse(JSON.stringify(pack));
 for(const arr of Object.values(copy.data.known))arr.sort((a,b)=>BigInt(a.prime)<BigInt(b.prime)?-1:BigInt(a.prime)>BigInt(b.prime)?1:0);
 function sorted(v){if(Array.isArray(v))return v.map(sorted);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])]));return v}
 return sorted(copy);
}
function reconstruct(read){
 const m=read("complete-model-manifest.json"),pack=loadGlobalModel(read);
 const x=m.new_projection_files.flatMap(read);
 for(const z of x){const fresh=globalProjection({S:z.support,mode:z.mode,prime:z.prime},z.moduli);if(JSON.stringify(fresh)!==JSON.stringify(z))throw Error("projection replay "+z.prime);}
 addGlobalBounds(pack.data,x,read("extended-triple-caps.json"));
 const high=read(m.all_308);if(addHighScreens(pack.data,high.files,read)!==m.high_groups)throw Error("support census");
 const result=canonicalPack(pack),saved=read("complete-model-inputs.json");
 if(JSON.stringify(result)!==JSON.stringify(saved))throw Error("materialized numerical model differs");
 return result;
}
module.exports={canonicalPack,reconstruct};
if(require.main===module){
 const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
 const {data,orientation}=reconstruct(read);
 for(const name of process.argv.slice(2))for(const row of read(name)){
  verifyBudgetRow(data,orientation,row);if(row.survivors[29+row.p]<=0)throw Error("nonpositive 29/30 row");
  console.log(row.i,row.survivors[29+row.p],row.N);
 }
}
