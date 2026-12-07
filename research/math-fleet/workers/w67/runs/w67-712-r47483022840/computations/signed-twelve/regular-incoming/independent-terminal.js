"use strict";
const {placementsRegular,balancedRegular,options129}=require("./degrees.js");
const {independentRows}=require("./independent-rows.js");
const {alternateSearch}=require("./alternate-search.js");
const assert=require("node:assert/strict");
const k=Number(process.argv[2]),offset=Number(process.argv[3]||0),end=Number(process.argv[4]||Infinity);
if(!Number.isInteger(k)||k<1||k>4)throw Error("Usage: node independent-terminal.js ISOLATES [START [END]]");
const memo=new Map(),receipt=[];let seen=0,viable=0;
for(const placement of placementsRegular(k)){
 const key=placement.counts.join(",");
 if(!memo.has(key))memo.set(key,independentRows(placement.counts));
 balancedRegular(placement,options129,sig=>{
   const i=seen++;if(!memo.get(key)(sig))return;
   const pos=viable++;if(pos<offset||pos>=end)return;
   const check=alternateSearch(sig);receipt.push([i,check.nodes,check.k4,check.filtered,check.possible]);
 });
}
const want=require("./independent-row-receipt.json").find(x=>x.k===k);assert.equal(viable,want.live);assert.equal(seen,want.signatures);
console.log(JSON.stringify({k,offset,end:Number.isFinite(end)?end:null,seen,viable,receipt}));
