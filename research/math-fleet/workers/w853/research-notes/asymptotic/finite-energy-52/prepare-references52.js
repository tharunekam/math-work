"use strict";
const fs=require("node:fs"),path=require("node:path"),z=require("node:zlib"),assert=require("node:assert/strict");
const t=require("./references52"),choices=require("./choices52.json");
const planes=[...t.initial(),...choices.seeds.map(t.plane)].map(p=>({base:p.base,cost:p.cost}));
assert.equal(planes.length,104);
fs.writeFileSync("planes52.json.gz",z.gzipSync(JSON.stringify(planes)));
const root=path.resolve(__dirname,"../../arithmetic"),col=path.join(root,"column-block-capacity");
const natural=require(path.join(root,"natural-occupancy-37-54.json")).find(r=>r.n===52);
const sources={};for(const n of ["four-block-certificate","tangent"])sources[n+".js"]=fs.readFileSync(path.join(col,n+".js"),"utf8");
function runtime({sources}) {
 const cache={};function get(n){n=n.replace(/^\.\//,"");if(cache[n])return cache[n];assert(sources[n+".js"]);const m={exports:{}};new Function("module","require",sources[n+".js"])(m,get);cache[n]=m.exports;return m.exports;}return {get};
}
const anchor=require("./fixed-law52").anchor52({sources,natural},runtime,choices.anchor,choices.groups);
fs.writeFileSync("anchor52.json",JSON.stringify(anchor));
