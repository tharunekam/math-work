"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=name=>fs.readFileSync(path.join(__dirname,name),"utf8"), words=name=>read(name).trim().split(/\s+/);
const {solveSingleStratum,finishStratum,gap74}=require("./high-pair.js");
for(const e of [73,74]){
 const a=solveSingleStratum(words("E"+e+"-H4.txt"));assert.deepEqual(a,JSON.parse(read("E"+e+"-first.json")));
 const b=finishStratum(a.roster);assert.deepEqual(b,JSON.parse(read("E"+e+"-terminal.json")));assert.equal(b.total.unrestricted,0);
 console.log(JSON.stringify({edges:e,first:a.totals,types:a.roster.length,last:b.total}));
}
for(const [i,name]of [[false,"conflict"],[true,"domains"]]){
 const x=gap74(words("E74-all.txt"),i);assert.deepEqual(x,JSON.parse(read("gap-"+name+".json")));assert.equal(x.total.orientations,0);
 console.log(JSON.stringify({gap:name,...x.total}));
}
