"use strict";
const {signRows,product}=require("./frozen-raw-search");
const {prepareAffine}=require("./prepared-affine-stage");
const seed=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8")).rows;
const targets=[97,103,108,112,119,123,129,131];
const checks=[];
for (const n of targets) {
  const held=Math.max(65,n-25);
  const fixed=seed.map((w,i)=>w.slice(0,Math.floor(held/(i+1))));
  const search=prepareAffine(seed,held,n);
  const r=search(fixed,1000000);
  if(!r.rows || product(signRows(r.rows,n),n).some(c=>Math.abs(c)>1))
    throw Error("lost an attained true prefix at "+n);
  checks.push({n,held,visits:r.visited});
}
console.log(JSON.stringify(checks));
