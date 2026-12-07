import fs from 'node:fs';
import {cardinalArea} from './exact_cardinality_area.mjs';
import {globalLines} from './inventory_area_and_scan.mjs';
import {eventBox} from './fixed_oblong_event_box.mjs';

// Generate the first input with 'node replay_N39_frontier.mjs > /tmp/n39-front.json'.
const [file,offset,step]=process.argv.slice(2);
const {records}=JSON.parse(fs.readFileSync(file,'utf8'));
const allowed=new Map();
for (const [mask,sides,path] of records) {
  if (sides.length!==3 || path.length!==1) continue;
  for (const s of sides) {
    if (!allowed.has(s)) allowed.set(s,new Set());
    allowed.get(s).add(mask);
  }
}
for (let side=Number(offset);side<=128;side+=Number(step)) {
  const probes=new Set();
  for (const mask of allowed.get(side)||[]) {
    for (const candidate of cardinalArea(mask,side,10)) probes.add(candidate);
  }
  let scan=0,states=0; const positive=[],incomplete=[];
  for (const candidate of probes) {
    if (!globalLines(side,candidate,false)) continue;
    scan++;
    const result=eventBox(side,side,candidate,250000);
    states+=result.visits;
    if (result.status==='witness') positive.push([candidate,result.solution]);
    if (result.status==='partial') incomplete.push(candidate);
  }
  console.log(JSON.stringify([side,probes.size,scan,states,positive,incomplete]));
}
