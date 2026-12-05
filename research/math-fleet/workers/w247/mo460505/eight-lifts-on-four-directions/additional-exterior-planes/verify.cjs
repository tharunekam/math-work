#!/usr/bin/env node
const fs = require("node:fs");
const path = require("node:path");
const { makeManyPhysicalWitness } = require("../verify-eight-cap.cjs");
const d = JSON.parse(fs.readFileSync(path.join(__dirname,"nine-planes.json"),"utf8"));
const run = makeManyPhysicalWitness(d.rootBlocks,d.sections,d.negativeDirections);
const exterior = run.physical.slice(-9).map(L=>new Set(L.flat()));
const last = exterior[8];
const intersections = exterior.slice(0,8).map(S=>[...S].filter(x=>last.has(x)).length);
const degrees = [0,1,2,3].map(v=>d.rootBlocks.filter(B=>B.includes(v)).length);
if(String(intersections)!=="3,3,1,1,1,1,0,0" || String(degrees)!=="12,12,13,13") throw Error("nine-plane signature mismatch");
console.log(JSON.stringify({...run.stats,ninthIntersections:intersections,corePencilSizes:degrees},null,2));
if(process.argv[2]==="--all-lines") console.log(JSON.stringify(run.physical));
