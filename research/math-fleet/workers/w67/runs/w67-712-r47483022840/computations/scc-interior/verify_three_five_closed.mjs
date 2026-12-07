import {readFileSync} from "node:fs";
import {buildSquareBranches,certifyMask,cases} from "./five_mark_coupled_cube.mjs";
const expected=JSON.parse(readFileSync(new URL("./three_five_closed_receipt.json",import.meta.url),"utf8"));
const catalogue=cases();if(catalogue.length!==16)throw Error("wrong orbit count");
for(const order of ["audit","catalogue"]){
  const results=catalogue.map(([labels,marked])=>certifyMask(labels,marked,buildSquareBranches(labels),order,[19,10]));
  if(JSON.stringify(results)!==JSON.stringify(expected[order]))throw Error("receipt mismatch "+order);
  const nodes=results.reduce((s,x)=>s+x.nodes,0),leaves=results.reduce((s,x)=>s+Object.values(x.exclusions).reduce((a,b)=>a+b,0),0);
  console.log(JSON.stringify({order,orbits:results.length,nodes,leaves,depth:Math.max(...results.map(x=>x.depth))}));
}
