import {readFileSync} from "node:fs";

import {relaxGeometry,validateCells} from "./reference-skyline.mjs";

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),"utf8"));
const expected=read("relaxed-contact-results.json"),base=read("near-134-packed.json").exact134.placed;
const controls=[];
for(const a of read("n39-six-anchor-label-trades.json").positiveAnchors){
 const records=[];
 for(const relaxed of [false,true]){
  const tot=a.tiles,missing=relaxed?[tot.at(-1)[0]]:[],known=relaxed?tot.slice(0,-1):tot;
  const free=relaxed?[known[1][0],known[4][0],known[7][0]]:[];
  const z=relaxGeometry(known,missing,free,58,70000);
  if(z.capped||!z.solution)throw Error("control failed");
  records.push({relaxed,nodes:z.nodes,cells:validateCells(z.solution,tot.map(t=>t[0]),58)});
 }
 controls.push([a.mask,records]);
}
if(JSON.stringify(controls)!==JSON.stringify(expected.controls))throw Error("control mismatch");
for(const group of expected.groups){
 const d=group.d;
 let cases=0,total=0,worst=0,deep=0;const cap=[];
 function choose(start,list){
  if(list.length===d){const z=relaxGeometry(base,[21],list,134,70000);
   cases++;total+=z.nodes;worst=Math.max(worst,z.nodes);deep=Math.max(deep,z.depth);
   if(z.capped)cap.push(list.slice());if(z.solution)throw Error("positive candidate "+JSON.stringify(z.solution));return;
  }
  for(let i=start;i<=base.length-d+list.length;i++){list.push(base[i][0]);choose(i+1,list);list.pop();}
 }
 choose(0,[]);
 if(JSON.stringify({d,cases,total,worst,deep,cap})!==JSON.stringify(group))throw Error("group mismatch");
 console.log(JSON.stringify(group));
}
