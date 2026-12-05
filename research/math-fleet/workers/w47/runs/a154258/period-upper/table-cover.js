"use strict";
const fs=require("node:fs");
const {shrink}=require("./period-fibers.js");
const {matrix}=require("./bounded-cover.js");
const {solveFixed}=require("../cardinal-25/period-pools/fixed-search.js");
function periodFactors(t) {
  const fs={};
  for (let d=2;d*d<=t;d++) {
    while (t%d===0) {t/=d;fs[d]=(fs[d]||0)+1;}
  }
  if (t>1) fs[t]=1;
  return fs;
}
function main() {
  const [tablePath,limitText,parityText,mode="search"]=process.argv.slice(2);
  const D=Number(limitText),parity=Number(parityText);
  const all=JSON.parse(fs.readFileSync(tablePath,"utf8"));
  if (!Number.isInteger(D)||D<6||D>all.limit||![0,1].includes(parity)) throw Error("invalid bound");
  const rows=all.periods.filter(([p,t])=>t<=D).map(([p,t])=>({p,t,fs:periodFactors(t)}));
  const {core,layers}=shrink(rows,parity);
  const size=24576,seed=35117;
  const search=mode==="inspect"?null:solveFixed(matrix(core,parity,size,seed),size,30000,18);
  console.log(JSON.stringify({period_upper:D,parity,table:tablePath.split("/").pop(),
    prime_count:rows.length,layers,core:core.map(r=>r.p),samples:size,seed,search},null,2));
}
main();
