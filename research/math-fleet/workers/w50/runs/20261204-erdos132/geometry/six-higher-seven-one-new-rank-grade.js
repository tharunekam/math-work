"use strict";
const {torus}=require("./six-higher-torus-charts.js");
const {makeSevenProbe}=require("./six-higher-seven-one-new-curve-sieve.js");
function gradeSevenDirection(chart,swap){if(chart.H.length!==7)throw Error('seven old values required');const q=makeSevenProbe(chart),checks=[],cases=[['old',0,0,true],['pair01',0,1,false],['pair23',2,3,false]];let closed=true;
 for(const [kind,a,b,old] of cases){let pending=null;for(const at of [37,41,59,67,83,97,103]){let v;try{v=q.probe(at,swap,a,b,old);}catch(error){if(error.message==='bad specialization degree'){checks.push({kind,at,badDegree:true});continue;}throw error;}
 const ids=v.remaining.map(row=>row.slice(0,2).join());pending=pending===null?ids:pending.filter(id=>ids.includes(id));
 checks.push({kind,at,seedPolynomials:v.tested,removedTorsionFactors:v.removed,constantSeeds:v.empty,rootCuts:v.runs,survivingSeedAssignments:pending.length});
 if(!pending.length)break;
 }if(!pending||pending.length){closed=false;checks.push({kind,unresolved:pending});}}
 return {h:chart.h,sites:chart.P,retainedCoordinate:swap?'V':'U',checks,closed};}
module.exports={gradeSevenDirection};
if(require.main===module){
const rows=require("./six-circular-angular-sections.json").higherSections;
for(const value of process.argv.slice(2)){const i=Number(value);if(!Number.isInteger(i)||rows[i]?.classes!==7)throw Error("expected seven-chord higher chart");for(const swap of [false,true])console.log(JSON.stringify({index:i,...gradeSevenDirection(torus(rows[i]),swap)}));}
}
