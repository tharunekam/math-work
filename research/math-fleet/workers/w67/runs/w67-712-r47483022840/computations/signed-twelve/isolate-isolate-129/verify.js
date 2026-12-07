"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8"),words=read("E73-H5.txt").trim().split(/\s+/);
const {prefilter73}=require("./filter.js"),{searchIsolatePair}=require("./lift.js");
for(let from=0;from<words.length;from+=500){
 const key=String(from).padStart(5,"0"),input=JSON.parse(read("chunks/input-"+key+".json")),old=[];
 for(let i=input.from;i<input.to;i++){const x=prefilter73(words[i],i);assert.deepEqual(x.count,input.perType[i-input.from]);for(const r of x.kept)old.push([i,...r]);}
 assert.deepEqual(old,input.kept);
 const final=JSON.parse(read("chunks/lift-"+key+".json")),out=searchIsolatePair(words,old);
 for(const k of Object.keys(out))assert.deepEqual(out[k],final[k]);assert.equal(out.total.legalLast,0);
}
console.log("Every E73/H5 parent and isolate restoration matched.");
