// Run against the complete order-specific tablecode text published at
// https://squaring.net/sq/ss/spss/oN/spssoN.txt. Source line indices start at zero.
import {readFileSync} from "node:fs";
import {fixedFrame} from "./fixed-square-contact-orientations.mjs";
const [orderText,path]=process.argv.slice(2),order=Number(orderText);
if (![28,29].includes(order) || !path) throw new Error("usage: node N48-targeted-perfect-contacts.mjs ORDER TABLECODE");
const cases=JSON.parse(readFileSync(new URL("../r121/n48-event-receipt.json",import.meta.url),"utf8")).cases;
const targets=cases.filter(c=>c.complement.length===order).map(c=>c.complement);
const stats={sources:0,intervalExcluded:0,orientationSearches:0,refinements:0,unresolved:[],solutions:[]};
for (const [line,record] of readFileSync(path,"utf8").trimEnd().split(/\r?\n/).entries()) {
  const [n,side,height,...sizes]=record.split("*")[0].trim().split(/\s+/).map(Number);
  if (n!==order || side!==height || sizes.length!==order || new Set(sizes).size!==order)
    throw new Error("invalid source row "+line);
  ++stats.sources;
  const sky=Array(side).fill(0),tiles=[];
  for (const k of sizes) {
    const y=Math.min(...sky),x=sky.indexOf(y);
    if (x+k>side || y+k>side || !sky.slice(x,x+k).every(v=>v===y)) throw new Error("source geometry "+line);
    sky.fill(y+k,x,x+k);
    tiles.push([k,x,y,k,k]);
  }
  if (!sky.every(y=>y===side)) throw new Error("source area "+line);
  const options={sourceSide:side,targets};
  function recordResult(result,joins) {
    if (result.status==="interval-incompatible") { ++stats.intervalExcluded; return; }
    if (result.status==="flexible") { stats.unresolved.push([line,joins]); return; }
    ++stats.orientationSearches;
    for (const [mask,geometry] of result.witnesses)
      stats.solutions.push({line,sourceSide:side,joins,mask,geometry});
  }
  const initial=fixedFrame(140,tiles,48,undefined,options);
  if (initial.status!=="flexible") { recordResult(initial,[]); continue; }
  const points=new Map();
  for (const [,x,y,w,h] of tiles)
    for (const [u,v] of [[x,y],[x+w,y],[x,y+h],[x+w,y+h]]) {
      const key=u+","+v;
      points.set(key,(points.get(key)??0)+1);
    }
  const crossings=[...points].filter(([,count])=>count===4).map(([key])=>key);
  if (!crossings.length || crossings.length>4) { stats.unresolved.push([line,crossings]); continue; }
  for (let mask=0; mask<2**crossings.length; ++mask) {
    const joins=new Map(crossings.map((p,i)=>[p,(mask>>i)&1]));
    ++stats.refinements;
    recordResult(fixedFrame(140,tiles,48,joins,options),[...joins]);
  }
}
console.log(JSON.stringify({order,caseIndices:cases.filter(c=>c.complement.length===order).map(c=>c.index),stats}));
