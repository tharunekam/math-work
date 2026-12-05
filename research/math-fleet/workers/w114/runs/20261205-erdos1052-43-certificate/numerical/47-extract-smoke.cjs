"use strict";
const fs = require("node:fs");
const {DegreeReader} = require("./47-degree-replay.cjs");
const [packetFile, positionsFile, cutsFile] = process.argv.slice(2);
const packet = fs.readFileSync(packetFile,"utf8");
const positions = JSON.parse(fs.readFileSync(positionsFile,"utf8"));
const cuts = JSON.parse(fs.readFileSync(cutsFile,"utf8"));
const rows = [];
for (const id of [0,19,478]) {
  const cut = cuts.chunks[id];
  const [_,start] = positions.cut_start_end.find(([i])=>i===id);
  const reader = new DegreeReader(packet,positions);
  [reader.bit,reader.byte,reader.index,reader.next]=start;
  const {state,native_xs,parentZ} = cut;
  const w = reader.step(state,parentZ);
  const ordered = native_xs.map(x=>w.costs[state.X.findIndex(y=>String(y)===String(x))]);
  rows.push({id,state,native_xs,parentZ,before:start,after:reader.position(),
    prices:{z:w.z,H:w.H,e:w.e,den:w.scale,rate:w.rate,a:ordered},children:w.children.map(t=>t.b)});
}
console.log(JSON.stringify(rows,null,2));
