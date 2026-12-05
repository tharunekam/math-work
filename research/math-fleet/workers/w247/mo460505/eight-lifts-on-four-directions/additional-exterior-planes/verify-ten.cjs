#!/usr/bin/env node
const fs=require("node:fs"),path=require("node:path");
const {makeManyPhysicalWitness}=require("../verify-eight-cap.cjs");
const d=JSON.parse(fs.readFileSync(path.join(__dirname,"ten-planes.json"),"utf8"));
const run=makeManyPhysicalWitness(d.rootBlocks,d.sections,d.negativeDirections);
const E=run.physical.slice(-10).map(T=>[...new Set(T.flat())]);
const lifts=E[8].filter(v=>E[9].includes(v)).sort((a,b)=>a-b);
const directions=P=>[...new Set(P.flat())].sort((a,b)=>a-b).join(",");
const distinctSupports=new Set(d.sections.map(directions)).size;
const pencils=[0,1,2,3].map(i=>d.rootBlocks.filter(B=>B.includes(i)).length);
if(distinctSupports!==9||String(lifts)!=="5,7,49"||pencils[2]!==13||pencils[3]!==13)throw Error("doubled exterior section mismatch");
console.log(JSON.stringify({...run.stats,distinctSupports,sharedPhysicalLine:lifts,corePencilSizes:pencils},null,2));
if(process.argv[2]==="--all-lines")console.log(JSON.stringify(run.physical));
