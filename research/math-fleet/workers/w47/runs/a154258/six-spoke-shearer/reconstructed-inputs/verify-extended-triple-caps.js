"use strict";
const fs=require("node:fs"),path=require("node:path");
const {checkedTripleCaps}=require("./verify-triple-factor-caps.js");
const {loadCompletePairs}=require("./replay-all-budgets.js");
function extendedRead(read){return n=>read(n==="triple-factor-caps.json"?"extended-triple-caps.json":n==="triple-factor-inputs.json"?"extended-triple-inputs.json":n)}
function loadExtendedModel(read){
 const pack=loadCompletePairs(read);
 for(const row of checkedTripleCaps(extendedRead(read))){
   const slot=Number(row.mode===3),key=row.S.join(",");
   if(pack.data.R[key][slot]!==row.previous)throw Error("Incorrect starting cap");
   pack.data.R[key][slot]=row.cap;
 }
 return pack;
}
module.exports={loadExtendedModel,extendedRead};
if(require.main===module){const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));const rows=checkedTripleCaps(extendedRead(read));console.log(JSON.stringify(rows.filter(r=>r.previous!==r.cap).map(r=>[r.S,r.mode,r.previous,r.cap])));}
