import fs from "node:fs";
import {fileURLToPath} from "node:url";
import {eventsFrom} from "./rectangle_interval_squares.mjs";

/** Every tile in a side-S square has label at most S-1. Enumerate every
 * subset of these labels with the required area, then solve its geometry.
 */
export function everyOblongInventory(side,cap=Infinity){
  if(!Number.isInteger(side)||side<2||side%2||side>64)throw Error("Expected an even side at most 64");
  const target=side*side,labels=[],witnesses=[],unresolved=[],byCount={};
  let candidates=0,nodes=0,projections=0,coordinateNodes=0;
  function visit(k,left,mask){
    if(!left){
      candidates++;
      const count=labels.length;
      byCount[count]??={candidates:0,witnesses:0,excluded:0,partial:0};
      byCount[count].candidates++;
      const m=mask.toString(16),r=eventsFrom(side,side,m,cap,true,"oblong");
      nodes+=r.visits;projections+=r.complete;coordinateNodes+=r.geoNodes;
      if(r.status==="witness"){byCount[count].witnesses++;witnesses.push({mask:m,tiles:r.solution});}
      else if(r.status==="excluded"){byCount[count].excluded++;}
      else{byCount[count].partial++;unresolved.push({mask:m,status:r.status,visits:r.visits});}
      return;
    }
    if(k===0||k*(k+1)*(k+2)/3<left)return;
    const area=k*(k+1);
    if(area<=left){labels.push(k);visit(k-1,left-area,mask|(1n<<BigInt(k-1)));labels.pop();}
    visit(k-1,left,mask);
  }
  visit(side-1,target,0n);
  return {side,candidates,nodes,projections,coordinateNodes,byCount,witnesses,unresolved};
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [s,out,cap]=process.argv.slice(2);
  fs.writeFileSync(out,JSON.stringify(everyOblongInventory(Number(s),cap?Number(cap):Infinity),null,2)+"\n");
}
