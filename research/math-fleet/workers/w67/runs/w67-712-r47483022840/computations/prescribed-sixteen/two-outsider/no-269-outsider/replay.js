"use strict";
const fs = require("node:fs"), path = require("node:path"), cp = require("node:child_process"), zlib = require("node:zlib");
const assert=require("node:assert/strict");
const {catalogueParents,extendOrbits13,compatible15,joinCount,searchLowOld13,packingReplay} = require("./engines");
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
 const catalog=catalogueParents(words[q],q,words,rows);
 const summary={matched:catalog.found,initial:0,cores:Object.keys(catalog.byCore).length,attachments:0,joined:0,histogram:{}};
 for(const [stem,starts]of Object.entries(catalog.byCore)){
  const [j,i]=stem.split(":").map(Number),old=words[j][i],row=rows[j].find(t=>t.idx===i);
  const g=extendOrbits13(old,starts),probe=compatible15(old,row,g.attachments),second=joinCount(old,row,g.attachments);
  assert(!probe.edges);assert.equal(probe.probes,second.calls);assert.equal(probe.best,second.maximum);
  summary.initial+=starts.length;summary.attachments+=g.attachments.length;summary.joined+=second.calls;
  for(const [k,v]of Object.entries(second.counts))summary.histogram[k]=(summary.histogram[k]||0)+v;
 }
 assert.deepEqual(summary,expected.high[q]);console.log(JSON.stringify({q,summary}));
}
for(const q of [217,218])for(const e of [173,174]){
 const summary={templates:0,tried:0,eligible:0,nodes:0};
 for(const row of rows[e])for(const r of row.rr)if(e===173||r.matching===1)for(const colour of r.c){
  const old=words[e][row.idx],x=searchLowOld13(13,old,r.z,colour,q,r.matching),y=packingReplay(old,colour,q);
  assert.equal(x.hits,0);assert.equal(x.tried,y.tested);assert.equal(x.eligible,y.eligible);
  summary.templates++;summary.tried+=x.tried;summary.eligible+=x.eligible;summary.nodes+=x.nodes;
 }
 assert.deepEqual(summary,expected.low[q+":"+e]);console.log(JSON.stringify({q,e,summary}));
}