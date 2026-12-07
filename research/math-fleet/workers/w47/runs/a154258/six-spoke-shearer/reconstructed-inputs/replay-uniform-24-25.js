"use strict";
const fs=require("node:fs"),path=require("node:path");
const {readModel,buildProblem,minimumSurvivors,fullOrientationScenarios,allowedLosses}=require("./replay-orientations.js");
const {auditMinimum}=require("./audit-matching.js");
const {loadFactorData}=require("./verify-period-factors.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function verifySingle(data,C,p,U,F,zeros,k,build,minimum){
 const full=fullOrientationScenarios(U,p,C),key=zeros.join(","),coverage=full.rows.filter(sc=>allowedLosses(sc,full,F).includes(key)).length;
 if(coverage!==full.rows.length)throw Error("Loss row does not cover every orientation");
 const f=j=>build(data,p,U,F,zeros,j),c=f(p),shape=t=>JSON.stringify([Array.from(t.grid[0]),Array.from(t.grid[1]),t.points]);
 for(const j of (p?[2,4,5]:[3]))if(shape(f(j))!==shape(c))throw Error("Eligible phase mismatch");
 const a=minimum(c,k);
 return {p,U,F,loss:zeros,k,orientations:coverage,...a};
}
function extendedData(read){
 const {data,orientation}=readModel(read);
 const factors=loadFactorData(read,true,false);
 for(const [S,m,oldCap,cap] of factors.caps){
   const c=data.R[S.join(",")],i=Number(m===3);
   if(c[i]!==oldCap)throw Error("Initial support cap changed");c[i]=cap;
 }
 if(data.R["19,31"][1]!==6)throw Error("Unexpected previous 3534-period bound");
 data.R["19,31"][1]=1;
 for(const z of [...read("two-residual-pair-incidences.json"),read("226-digit-incidence.json"),...factors.rows]){
   const group=(data.known[z.support.join(",")]??=[]);
   if(group.some(v=>String(v.prime)===z.prime))throw Error("Repeated factor in model");group.push(z);
 }
 return {data,orientation};
}
module.exports={extendedData,verifySingle};
if(require.main===module){
 const {data,orientation}=extendedData(read);
 for(const {expanded,recurrence} of read("uniform-24-25-census.json")){
   const {p,U,F,loss,k}=expanded;
   const a=verifySingle(data,orientation,p,U,F,loss,k,buildProblem,minimumSurvivors);
   const b=auditMinimum(buildProblem(data,p,U,F,loss,p),k);
   if(JSON.stringify(a)!==JSON.stringify(expanded)||JSON.stringify(b)!==JSON.stringify(recurrence)||a.survive!==b.survive||a.survive<=0)throw Error("Census failed on "+U);
   console.log(p+" "+U.join(",")+" "+a.survive+"/"+a.N+" for "+a.orientations+" orientations");
 }
}
