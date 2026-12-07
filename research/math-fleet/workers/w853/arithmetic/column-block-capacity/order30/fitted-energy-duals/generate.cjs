"use strict";
function generate(stock, checker, assign, fit, n, prefix, rounds=16) {
  const leaves=[];
  function visit(p) {
    const r=fit(stock,checker,assign,n,p,rounds);
    if(r.energy) return;
    if(r.receipt) { leaves.push(r.witness); return; }
    if(p.length===n-1) throw Error("unresolved endpoint "+p.join(","));
    for(let d=1;d<n;d++) if(!p.includes(d)) visit([...p,d]);
  }
  visit(prefix);
  return {root:prefix,witnesses:leaves};
}
module.exports={generate};
if(require.main===module) {
  const fs=require("node:fs"),path=require("node:path");
  const inputs=require("./stock-inputs.json");
  inputs["energy-dual-check.js"]=fs.readFileSync(path.join(__dirname,"energy-dual-check.js"),"utf8");
  const stock=require("./loader")(inputs),prefix=JSON.parse(process.argv[2]);
  const result=generate(stock,stock.get("./energy-dual-check"),require("./energy-dual").assign,
     require("./fit-price.cjs").fitAndCertify,30,prefix);
  process.stdout.write(JSON.stringify(result)+"\n");
}
