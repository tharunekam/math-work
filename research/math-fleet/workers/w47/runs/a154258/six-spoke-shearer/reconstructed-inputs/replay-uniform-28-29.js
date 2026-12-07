"use strict";
const fs=require("node:fs"),path=require("node:path");
const {loadCompletePairs,verifyBudgetRow}=require("./replay-all-budgets.js");
const {checkedTripleCaps}=require("./verify-triple-factor-caps.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function loadTripleModel(read){
 const pack=loadCompletePairs(read);
 for(const row of checkedTripleCaps(read)){
   const key=row.S.join(","),i=Number(row.mode===3);
   if(pack.data.R[key][i]!==row.previous)throw Error("Wrong starting cap");
   pack.data.R[key][i]=row.cap;
 }
 return pack;
}
module.exports={loadTripleModel};
if(require.main===module){
 const {data,orientation}=loadTripleModel(read);
 for(const row of read("uniform-28-29-census.json")){
   verifyBudgetRow(data,orientation,row);
   if(row.survivors[28+row.p]<=0)throw Error("Expected positive lower bound");
   console.log([row.p,row.U.join(","),row.survivors[28+row.p],row.N].join(" "));
 }
}
