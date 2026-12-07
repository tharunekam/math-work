"use strict";
const fs=require("node:fs"),path=require("node:path");
const {mixedModel}=require("./load-mixed-model.js");
const {buildProblem,fullOrientationScenarios,allowedLosses}=require("./replay-orientations.js");
const {grayBudgetBounds,independentBudget}=require("./mixed-pair-budgets.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function verifyRow(pack,row){
  const {data,orientation}=pack,{p,U,F,loss,i}=row;
  const sc=fullOrientationScenarios(U,p,orientation);
  if(sc.rows.length!==row.orientations||sc.rows.some(z=>!allowedLosses(z,sc,F).includes(loss.join(","))))throw Error("orientation coverage "+i);
  const build=j=>buildProblem(data,p,U,F,loss,j,false,true),c=build(p);
  const shape=z=>JSON.stringify([Array.from(z.grid[0]),Array.from(z.grid[1]),z.points]);
  const base=shape(c);for(const j of (p?[2,4,5]:[3]))if(shape(build(j))!==base)throw Error("phase "+i);
  const a=grayBudgetBounds(c),k=30+p,b=independentBudget(c,k);
  if(a.N!==row.N||b.N!==a.N||a.endpoints!==row.endpoints||a.endpoints!==b.endpoints||
     JSON.stringify(a.survivors)!==JSON.stringify(row.survivors)||row.independent_budget!==k||
     b.survive!==row.independent_numerator||b.survive!==a.survivors[k])throw Error("mixed endpoint disagreement "+i);
}
module.exports={verifyRow};
if(require.main===module){
  const pack=mixedModel(read);if(JSON.stringify(pack)!==JSON.stringify(read("mixed-model-inputs.json")))throw Error("model snapshot");
  for(const n of process.argv.slice(2))for(const z of read(n)){verifyRow(pack,z);console.log(z.i,z.independent_numerator,z.N);}
}
