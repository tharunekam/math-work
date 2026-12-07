"use strict";
const fs=require("node:fs"), path=require("node:path");
const {pairProjection}=require("./verify-two-residuals.js");
const row=JSON.parse(fs.readFileSync(path.join(__dirname,"226-digit-incidence.json"),"utf8"));
const expected=[row.prime,row.mode,row.full,row.partial];
for(const direct of [false,true]) {
  const got=pairProjection(row.support,row.mode,row.prime,direct);
  if(JSON.stringify(got)!==JSON.stringify(expected))throw Error("Prime-incidence disagreement");
}
console.log("Both period and incidence enumerators agree on six full and twelve partial projections.");
