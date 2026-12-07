"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8"),words=n=>read(n).trim().split(/\s+/);
const {restoreFirst130,final130}=require("./high-pair.js"),{isolateSeven}=require("./isolate-seven.js");
for(const u of [1,2]){
 const a=restoreFirst130(words("E74-H4.txt"),u);assert.deepEqual(a,JSON.parse(read("u"+u+"-first.json")));
 const total={eligible:0,degreeCompatible:0,holeGraphs:0,k4Free:0},res=[],pos=[];
 for(const c of a.roster){const r=final130(c,u);res.push(r.stats);pos.push(...r.witness);for(const k of Object.keys(total))total[k]+=r.stats[k];}
 assert.deepEqual({total,res,pos},JSON.parse(read("u"+u+"-regular.json")));assert.equal(total.k4Free,0);
 console.log(JSON.stringify({u,parents:a.roster.length,...total}));
}
const s=isolateSeven(words("E75-all.txt"));assert.deepEqual(s,JSON.parse(read("isolate-seven.json")));assert.equal(s.sum.signedRegular,0);

const {independentLast}=require("./independent.js");
for(const u of [1,2]){
 const roster=JSON.parse(read("u"+u+"-first.json")).roster;
 const size=u===1?500:250;
 for(let lo=0;lo<roster.length;lo+=size){
  const want=JSON.parse(read("independent/u"+u+"-"+String(lo).padStart(5,"0")+".json")),total={eligible:0,k4Free:0,signedRegular:0},rec=[],positive=[];
  for(let i=lo;i<want.high;i++){const x=independentLast(roster[i],u);rec.push(x.stats);for(const k of Object.keys(total))total[k]+=x.stats[k];for(const z of x.positive)positive.push([i,z]);}
  assert.deepEqual({u,low:lo,high:want.high,total,rec,positive},want);assert.equal(total.signedRegular,0);
 }
}
console.log("Both degree-first and tetrahedron-first decisions, and the isolate-pair restoration, matched.");
