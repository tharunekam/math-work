"use strict";
const {bank,scan}=require("./six-higher-eight-pin-curve-sieve.js");
const {torus}=require("./six-higher-torus-charts.js");
function gradeEight(chart){if(chart.H.length!==8)throw Error('expected eight realized old chords');const {G}=bank(chart),active=G.map((s,i)=>s.every(z=>z.length)?i:-1).filter(i=>i>=0),projections=[];
 for(const swap of [false,true]){const checks=[],passed=new Set(),pending=new Map();
 for(const s of [37,41,59,67,83,97,103]){let anchors=active.filter(i=>!passed.has(i));if(passed.size>=2)break;anchors=anchors.slice(0,s===37?2:8);
 if(!anchors.length)break;let q;try{q=scan(chart,s,swap,anchors);}catch(error){if(error.message==='bad specialization degree'){checks.push({at:s,badDegree:true});continue;}throw error;}
 const slots={};for(const a of anchors){const inds=q.unresolved.filter(z=>z.anchor===a).map(z=>z.word),next=pending.has(a)?inds.filter(i=>pending.get(a).includes(i)):inds;pending.set(a,next);slots[a]=next.length;if(!next.length)passed.add(a);}checks.push({at:s,anchors,seedPolynomials:q.Fcount,removedTorsionFactors:q.factors,rootCuts:q.systems,stillPossible:slots});}
 projections.push({retainedCoordinate:swap?'V':'U',passedAnchors:[...passed],checks,...(passed.size<2?{unresolved:[...pending]}:{})});}
 return {h:chart.h,sites:chart.P,projections,closed:projections.every(z=>z.passedAnchors.length>=2)};}
const rows=require("./six-circular-angular-sections.json").higherSections;
for(const value of process.argv.slice(2)){const i=Number(value);if(!Number.isInteger(i)||!rows[i]||rows[i].classes!==8)throw Error('expected eight-chord higher chart');console.log(JSON.stringify({index:i,...gradeEight(torus(rows[i]))}));}
