"use strict";
const fs=require("node:fs"),path=require("node:path");
const {characteristicModel}=require("./load-characteristic-model.js");
const {buildProblem,fullOrientationScenarios,allowedLosses}=require("./replay-orientations.js");
const {grayBudgetBounds,independentBudget}=require("./mixed-pair-budgets.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function calculateRow(pack,row){
  const {data,orientation}=pack,{p,U,F,loss,i}=row;
  const sc=fullOrientationScenarios(U,p,orientation);
  if(sc.rows.length!==row.orientations||sc.rows.some(z=>!allowedLosses(z,sc,F).includes(loss.join(","))))throw Error("orientation coverage "+i);
  const build=j=>buildProblem(data,p,U,F,loss,j,false,true),c=build(p);
  const shape=z=>JSON.stringify([Array.from(z.grid[0]),Array.from(z.grid[1]),z.points]);
  const base=shape(c);for(const j of (p?[2,4,5]:[3]))if(shape(build(j))!==base)throw Error("phase "+i);
  const a=grayBudgetBounds(c),k=a.survivors.reduce((last,v,i)=>v>0?i:last,0),b=independentBudget(c,k);
  if(b.N!==a.N||a.endpoints!==b.endpoints||a.survivors[k]!==b.survive)throw Error("two survivor methods disagree");
  return {i,p,U,F,loss,orientations:sc.rows.length,N:a.N,endpoints:a.endpoints,survivors:a.survivors,independent_budget:k,independent_numerator:b.survive};
}
module.exports={calculateRow};
if(require.main===module){
  const files=process.argv.slice(2),pack=characteristicModel(read);
  for(const n of files)for(const z of read(n)){const actual=calculateRow(pack,z);if(JSON.stringify(actual)!==JSON.stringify(z))throw Error("residual row "+z.i);console.log(z.i,z.independent_numerator,z.N);}
}
