"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8"),words=read("E73-H4.txt").trim().split(/\s+/);
const {restoreFirst130,final130}=require("./marked.js"),{independentLast}=require("./independent.js");
const a=restoreFirst130(words,2);assert.deepEqual(a,JSON.parse(read("first.json")));
const pri=JSON.parse(read("terminal.json")),sec=JSON.parse(read("raw-terminal.json"));
for(const [i,c]of a.roster.entries()){
 const x=final130(c,2),y=independentLast(c,2);assert.deepEqual(x.stats,pri.res[i]);assert.deepEqual(y.stats,sec.rec[i]);
 assert.equal(x.stats.k4Free,0);assert.equal(y.stats.signedRegular,0);assert.equal(x.stats.eligible,y.stats.eligible);
}
console.log(JSON.stringify({parents:a.roster.length,primary:pri.total,independent:sec.total}));
