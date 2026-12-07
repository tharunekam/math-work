"use strict";
const fs = require("node:fs"), path = require("node:path"), cp = require("node:child_process"), zlib = require("node:zlib");
const assert=require("node:assert/strict");
const {oneHoleTransport,extendOrbits13,compatible268} = require("./engines");
const repo=process.argv[2], roster=process.argv[3], expected=require("./receipt.json");
if(!repo||!roster)throw Error("node replay.js REPO MARKED269_DIRECTORY");
const ids={173:"b2d1adc82e4a171eed973c1451fce92f295535ef",174:"f5e08c85697be5f82cf867a77c0e66c370926f6a",219:"ee1de13a905c2f17aaaa87d410d86acc6e5967d8",220:"57cf51797ba3bd9ac1fa52c32d5a7ede36f44766"};
const words={}, rows={};
for(const [s,id] of Object.entries(ids)){
 const raw=cp.execFileSync("git",["-C",repo,"cat-file","blob",id],{maxBuffer:30*1024*1024});
 words[s]=(raw[0]===31&&raw[1]===139?zlib.gunzipSync(raw):raw).toString("utf8").trim().split(/\s+/);
 assert.equal(words[s].length,({173:13577,174:138,219:34458,220:286})[s]);
}
for(const e of [173,174]){
 const by=new Map();
 for(const file of fs.readdirSync(roster).filter(s=>s.startsWith("marked-"+e+"-")&&s.endsWith(".tsv")).sort()){
  for(const line of fs.readFileSync(path.join(roster,file),"utf8").trim().split(/\r?\n/)){
   const [ii,zz,DD,kk,orbit,stabilizer,colour]=line.split("\t"), idx=+ii;
   if(!by.has(idx))by.set(idx,{idx,rr:[]});by.get(idx).rr.push({z:+zz,D:+DD,matching:+kk,c:[colour]});
  }
 }
 rows[e]=[...by.values()];
 assert.equal(rows[e].reduce((s,x)=>s+x.rr.length,0),e===173?863:11275);
}
for(const q of [219,220]){
 const c=oneHoleTransport(words[q],q,words,rows),s={...c.status,cores:Object.keys(c.byCore).length,initial:0,all:0,joins:0,maximum:0};
 for(const [stem,starts]of Object.entries(c.byCore)){const [e,i]=stem.split(':').map(Number),w=words[e][i],r=rows[e].find(x=>x.idx===i),o=extendOrbits13(w,starts),t=compatible268(w,r,o.attachments);
 if(t.edges)throw Error("found a physical improvement");s.initial+=starts.length;s.all+=o.attachments.length;s.joins+=t.probes;s.maximum=Math.max(s.maximum,t.best);}
 assert.deepEqual(s,expected[q]);console.log(JSON.stringify({q,s}));
}
