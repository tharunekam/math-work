#!/usr/bin/env node
"use strict";
const fs = require("node:fs");
const crypto = require("node:crypto");
const [originalFile, fullFile, outputFile] = process.argv.slice(2);
const original = fs.readFileSync(originalFile,"utf8");
const full = fs.readFileSync(fullFile,"utf8");
const blob = s => crypto.createHash("sha1").update("blob "+Buffer.byteLength(s)+"\0"+s).digest("hex");
if (blob(original)!=="4812a4a9e6e62116143fc08e93591d6bb7fef673" ||
    blob(full)!=="4ce96a071232b597569ae06b422a43a729586abb")
  throw Error("Unexpected parent or registered leaf bytes");

function section(s,namespace) {
  const begin="namespace "+namespace+"\n", end="end "+namespace+"\n";
  const first=s.indexOf(begin), last=s.indexOf(end,first);
  if(first<0 || last<0) throw Error("Missing namespace "+namespace);
  return s.slice(first,last+end.length);
}
let source=original;
for(const n of ["MathFleet.W114.ZeroThree","MathFleet.W114.ZeroThree.Branch61Compact"]){
  source=source.replace(section(source,n),section(full,n));
}
if(source.split("successorList b D xs r.cutoff").length!==3)
  throw Error("Unexpected zero-child fuel projections");
source=source.replaceAll("successorList b D xs r.cutoff","successorList l b D xs r.cutoff");

const head=source.indexOf("theorem fromZeroRows\n");
const first=source.indexOf("  have v2 :",head), end=source.indexOf("  exact v28\n",first);
if(head<0 || first<0 || end<0) throw Error("Missing finite positive tree");
const inputs=source.slice(head,first), body=source.slice(first,end);
const states=new Map([...inputs.matchAll(/^    \(v(\d+) : (Derives .+)\)$/gm)].map(m=>[m[1],m[2]]));
const rows=[...body.matchAll(/^  have v(\d+) : (Derives [^\n]+) := by\n/gm)];
if(rows.length!==17 || states.size!==4) throw Error("Unexpected witness graph");
let decl="", call="";
for(const [i,row] of rows.entries()){
  const proof=body.slice(row.index+row[0].length,rows[i+1]?.index??body.length).trimEnd();
  const uses=[...new Set([...proof.matchAll(/\bexact v(\d+)\b/g)].map(m=>m[1]))];
  if(uses.some(name=>!states.has(name))) throw Error("Forward child proof");
  const args=uses.map(n=>" (v"+n+" : "+states.get(n)+")").join("");
  const params=uses.map(n=>" v"+n).join("");
  if(i) decl+="set_option maxRecDepth 32768 in\nset_option maxHeartbeats 10000000 in\n";
  decl+="private noncomputable def checkedRow"+row[1]+args+" :\n    PLift ("+row[2]+") := ⟨by\n"
      +proof.replace(/^  /gm,"")+"⟩\n\n";
  call+="  have v"+row[1]+" := (checkedRow"+row[1]+params+").down\n";
  states.set(row[1],row[2]);
}
source=source.slice(0,head)+decl+inputs+call+source.slice(end);
const decisions=(source.match(/^noncomputable def (?:cut|p)\d+ := [CD] /gm)||[]).length;
if(decisions!==171 || Buffer.byteLength(source)!==163281 || !source.includes("theorem OMA.solution") ||
   /\b(?:sorry|admit|native_decide|axiom)\b/.test(source))
  throw Error("Incomplete registered witness");
fs.writeFileSync(outputFile,source);
