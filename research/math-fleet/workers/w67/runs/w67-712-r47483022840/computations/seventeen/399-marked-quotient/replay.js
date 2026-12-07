"use strict";
const fs = require("node:fs");
const path = require("node:path");
const git = require("node:child_process");
const {ordinaryGroup,flagOrbits,enumerateColours,colourOrbits,remarkProfile} = require("./orbits.js");
const repo = process.argv[2], flagsDir = process.argv[3];
if (!repo||!flagsDir) throw Error("Usage: node replay.js /path/to/math-work /path/to/equality-flag-packet");
const sources={274:"8fac6197c01e184b08e8e3ea4d1832b4155132d1",275:"30ed884ef24c8f95d9d9dcfa35dcf0fa00b55601"};
for (const e of [274,275]) {
  const words=git.execFileSync("git",["-C",repo,"cat-file","blob",sources[e]],{encoding:"utf8"}).trim().split(/\s+/);
  const flags=fs.readFileSync(path.join(flagsDir,"flags-"+e+".tsv"),"utf8").trimEnd().split("\n").map(l=>l.split("\t").slice(0,5).map(Number));
  const rows=[];
  let ordered=0,unordered=0,exchange=0,doubleMarked=0,swapMarks=0,mass=0;
  for(const [i,word] of words.entries()){
    const relevant=flags.flatMap(([old,z,D],j)=>i===old?[[j,z,D]]:[]);
    if(!relevant.length)continue;
    const result=flagOrbits(word,relevant.map(v=>v.slice(1)));
    for(const orbit of result.orbits){
      const j=relevant[orbit.representative][0],[,z,D,,count]=flags[j];
      const colors=[];
      const res=enumerateColours(word,z,D,c=>colors.push(c));
      if(Number(res.count)!==count||colors.length!==count||orbit.members.some(t=>flags[relevant[t][0]][4]!==count))throw Error("count");
      const classes=colourOrbits(colors,orbit.stabilizer);
      ordered+=classes.ordered;unordered+=classes.unordered;exchange+=classes.exchange;
      for(const R of classes.representatives){
        rows.push([i,z,D,orbit.members.length,orbit.stabilizer.order,R.orderedOrbit,R.pairOrbit,R.rootExchange?1:0,R.colour].join("\t"));
        const secondary=remarkProfile(word,z,R.colour);
        if(secondary.other)doubleMarked++;
        if(secondary.interchange)swapMarks++;
        mass+=orbit.members.length*R.pairOrbit;
      }
    }
  }
  const got=rows.join("\n")+"\n",saved=fs.readFileSync(path.join(__dirname,"representatives-"+e+".tsv"),"utf8");
  if(got!==saved)throw Error("physical roster mismatch");
  console.log(JSON.stringify({e,ordered,unordered,exchange,doubleMarked,swapMarks,mass}));
}
