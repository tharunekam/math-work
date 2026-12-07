import {readFileSync, writeFileSync} from "node:fs";
import {resolve} from "node:path";
import {allLifts} from "../n51-diagonal/signed_squared_square_lifts.mjs";

const twoSquares=[];
for(let n=2;n<=160;n++){
  const area=n*(n+1)*(n+2)/3;
  for(let a=2;2*a*a<=area;a+=2){
    const b=Math.floor(Math.sqrt(area-a*a));
    if(b*b+a*a===area && b%2===0 && b>=n+1)twoSquares.push([n,a,b]);
  }
}
const sides=new Set(twoSquares.flatMap(([,a,b])=>[a,b]));
const read=name=>readFileSync(new URL("../n51-diagonal/"+name,import.meta.url),"utf8");
const perfect=read("perfect-square-seeds-21-24.jsonl").trim().split(/\r?\n/).map(JSON.parse);
const imperfect=JSON.parse(read("imperfect-squared-layouts-13-20.json")).seeds.map(({side,squares})=>
  [side,squares.map(([s,x,y])=>[s,x,y,s,s])]);
const templates=[...perfect,...imperfect], seen=new Map(), select=(process.argv[3]||"");
for(const [i,[s,rows]]of templates.entries()){
  const r=allLifts(s,rows,353,0,undefined,Math.max(...sides));
  for(const [hex,[side,tiles,certificate]]of r.out??[]){
    if(!sides.has(side))continue;
    if(select && select===hex){writeFileSync(resolve(process.argv[2],"selected-square.json"),JSON.stringify({side,tiles,i,certificate})+"\n");process.exit(0);}
    if(!seen.has(hex))seen.set(hex,[hex,side,i,...certificate]);
  }
}
if(select)throw Error("requested square template not found");
if(templates.length!==219||twoSquares.length!==48||seen.size!==72521)throw Error("catalogue changed");
writeFileSync(resolve(process.argv[2],"dimensions.json"),JSON.stringify(twoSquares)+"\n");
writeFileSync(resolve(process.argv[2],"signed-square-templates.json"),JSON.stringify([...seen.values()])+"\n");
console.log(JSON.stringify({templates:templates.length,dimensionPairs:twoSquares.length,inventoryMasks:seen.size}));
