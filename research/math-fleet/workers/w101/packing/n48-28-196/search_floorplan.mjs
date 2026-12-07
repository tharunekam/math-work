import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {sequenceFloorplan} from "../n51-diagonal/sequence_pair_floorplan.mjs";
import {geometryOrders,orientByChains} from "../n51-diagonal/orient_sequence_chain.mjs";

function validateBox(labels, tiles, width, height, requiredArea) {
  const cells = new Uint8Array(width * height), used = new Set();
  let area=0;
  for (const [k,x,y,w,h] of tiles) {
    if (used.has(k) || !labels.includes(k) || Math.min(w,h)!==k || Math.max(w,h)!==k+1 ||
        ![x,y,w,h].every(Number.isInteger) || x<0 || y<0 || x+w>width || y+h>height)
      throw Error("Invalid positioned oblong " + k);
    used.add(k);
    for(let j=y;j<y+h;j++) for(let i=x;i<x+w;i++) {
      if(cells[j*width+i]++) throw Error("Overlap");
      area++;
    }
  }
  if(used.size!==labels.length || area!==requiredArea) throw Error("Incomplete inventory");
}

export function floorRun(side,input,options) {
  const tiling=[...input].sort((a,b)=>a[0]-b[0]),labels=tiling.map(t=>t[0]);
  const area=labels.reduce((s,k)=>s+k*(k+1),0);
  if(area!==side*side)throw Error("Area does not form the prescribed square");
  const orders=geometryOrders(tiling);
  const trial=sequenceFloorplan(side,labels,tiling,{...options,initialOrders:orders??undefined,tileKind:"oblong"});
  validateBox(labels,trial.bestLayout,trial.bestBox[0],trial.bestBox[1],area);
  const audited=orientByChains(labels,trial.bestA,trial.bestB,side,{tileKind:"oblong",cap:300000,preferred:trial.bestF});
  if(audited.witness)validateBox(labels,audited.witness,side,side,area);
  if(trial.full && audited.status!=="WITNESS")throw Error("Failed to replay positive floorplan");
  return {side,area,labels,options,usedGeometryOrders:Boolean(orders),bestBox:trial.bestBox,
    coordinates:trial.bestLayout,orders:[trial.bestA,trial.bestB],orientations:trial.bestF,
    extentSearchRecords:trial.recordCount,fixedOrderOrientationSearch:audited,
    witness:audited.witness??(trial.full?trial.bestLayout:null)};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [file,seed,steps,restarts]=process.argv.slice(2),s=JSON.parse(readFileSync(file,"utf8"));
  console.log(JSON.stringify(floorRun(196,s.allCoordinates,{seed:+seed,steps:+steps,
    restarts:+restarts,temperature:1.25,chainMoves:0.22})));
}
