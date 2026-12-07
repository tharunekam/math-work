"use strict";
const {auditMinimum}=require("./audit-matching.js");
const fs=require("node:fs"),path=require("node:path");
const {readModel,buildProblem,minimumSurvivors,solveFree}=require("./replay-orientations.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
const {data,orientation}=readModel(read);
const extra=read("two-residual-pair-incidences.json");
data.R["19,31"][1]=1;
extra.push(read("226-digit-incidence.json"));
for(const z of extra)(data.known[z.support.join(",")]??=[]).push(z);
let [p,U,F,k]=[1,[7,17,19,23,29,31],[19,29,31],25];
const args=process.argv.slice(2);
if(args.length){
 if(args.length!==4)throw Error("Supply parity, tuple, free coordinates and budget");
 [p,U,F,k]=[Number(args[0]),args[1].split(",").map(Number),args[2]?args[2].split(",").map(Number):[],Number(args[3])];
 if(![0,1].includes(p)||U.length!==6||U.some((q,i)=>![7,11,13,17,19,23,29,31].includes(q)||(i&&U[i-1]>=q))||F.some(q=>!U.includes(q))||new Set(F).size!==F.length||!Number.isInteger(k)||k<0||k>42)throw Error("Invalid six-spoke arguments");
}
const outcome=solveFree(data,orientation,p,U,F,k,buildProblem,minimumSurvivors);
for(const row of outcome.rows){
 const alt=auditMinimum(buildProblem(data,p,U,F,row.loss,p),k);
 if(alt.survive!==row.survive||alt.N!==row.N||alt.endpoints!==row.endpoints)throw Error("Expanded and recurrence results differ");
}
console.log(JSON.stringify(outcome));
