import fs from "node:fs";
import {solveProjection} from "./projection.mjs";
const saved=JSON.parse(fs.readFileSync(new URL("projection-results.json",import.meta.url),"utf8"));
for(const [i,input] of saved.inputs.entries()){
 const found=solveProjection(input,saved.settings);
 if(JSON.stringify(found)!==JSON.stringify(saved.cases[i]))throw Error("different event census for "+input.mask);
 console.log(input.mask,found.status,found.rounds.map(r=>r.stats.nodes).reduce((a,b)=>a+b,0));
}
