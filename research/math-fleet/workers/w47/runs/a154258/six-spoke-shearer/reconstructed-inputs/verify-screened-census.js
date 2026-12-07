"use strict";
const fs=require("node:fs"),path=require("node:path");
const {loadGlobalModel}=require("./verify-global-census.js");
const {verify}=require("./verify-high-support-screens.js");
const {verifyBudgetRow}=require("./replay-all-budgets.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function addHighScreens(data,files,read){
 const ids=new Set();
 for(const f of files)for(const row of read(f)){
  const k=row.S.join(","),idx=Number(row.mode===3),id=k+"/"+row.mode;
  if(ids.has(id)||row.S.length<4||data.R[k][idx]!==row.previous)throw Error("wrong or repeated starting cap "+id);
  ids.add(id);data.R[k][idx]=Math.min(row.previous,verify(row));
 }
 return ids.size;
}
module.exports={addHighScreens};
if(require.main===module){
 const {data,orientation}=loadGlobalModel(read),manifest=read(process.argv[2]||"high-support-census-74.json");
 if(addHighScreens(data,manifest.files,read)!==manifest.group_count)throw Error("wrong table size");
 for(const row of manifest.rows){verifyBudgetRow(data,orientation,row);if(row.survivors[manifest.target_even+row.p]<=0)throw Error("nonpositive case");console.log(row.i,row.survivors[manifest.target_even+row.p],row.N)}
}
