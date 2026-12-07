import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {improveBoard, separateRectangles} from "../n51-diagonal/guided_oblong_coordinates.mjs";

function cells(side, labels, tiles) {
  const owners = new Uint8Array(side * side), seen = new Set();
  for (const [k,x,y,w,h] of tiles) {
    if (seen.has(k) || !labels.includes(k) || ![x,y,w,h].every(Number.isInteger) ||
        Math.min(w,h) !== k || Math.max(w,h) !== k+1 || x < 0 || y < 0 || x+w > side || y+h > side)
      throw Error("Invalid placement " + k);
    seen.add(k);
    for (let j=y; j<y+h; j++) for (let i=x; i<x+w; i++) owners[j*side+i]++;
  }
  let gaps=0, pairOverlap=0;
  for (const n of owners) { if (!n) gaps++; pairOverlap+=n*(n-1)/2; }
  return {tiles:seen.size, gaps, pairOverlap, covered:side*side-gaps};
}

export function runCase(record, geometry, steps, trials, seed) {
  const first=record.first_square, labels=[...geometry.tiles].sort((a,b)=>a-b), side=geometry.side;
  const small=cells(first.side,first.coordinates.map(t=>t[0]),first.coordinates);
  if (small.gaps || small.pairOverlap ||
      [...labels,...first.coordinates.map(t=>t[0])].sort((a,b)=>a-b).some((v,i)=>v!==i+1) ||
      labels.length+first.coordinates.length!==48) throw Error("The two inventories do not partition the prefix");
  const partial=geometry.pieces.map(p=>[p.k,p.x,p.y,p.width,p.height]);
  const before=cells(side,labels,partial);
  if (before.pairOverlap || before.covered!==geometry.area) throw Error("Seed geometry differs");
  const options={seed,steps,restartAfter:350,mode:"events",mustMove:true,rotateLargest:true};
  const improved=improveBoard(side,labels,partial,options);
  const all=cells(side,labels,improved.bestAll),safe=cells(side,labels,improved.safeTiles);
  if (all.tiles!==labels.length || all.gaps!==improved.vacantArea || all.pairOverlap!==improved.bestOverlap ||
      safe.covered!==improved.safeArea || safe.pairOverlap) throw Error("Independent cell validation failed");
  const orderOptions={seed:seed+1,trials,cap:6000,jitter:3,release:0.12,rotationProb:0.025,rotateLargest:true};
  const order=separateRectangles(side,labels,improved.bestAll,orderOptions);
  const full=order.witness || (all.pairOverlap===0 ? improved.bestAll : null);
  if (full) {
    const check=cells(side,labels,full);
    if (check.gaps || check.pairOverlap || check.tiles!==labels.length) throw Error("Incomplete solution");
  }
  return {first_mask:first.mask,initial:before,options,orderOptions,bestAllCells:all,safeCells:safe,
    safeCoordinates:improved.safeTiles,allCoordinates:improved.bestAll,bestIteration:improved.bestAt,
    orderStats:order.stats,orderBestOverlap:order.bestGap,orderBest:order.best,witness:full};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [casesPath,seedPath,index,steps,trials,seed]=process.argv.slice(2);
  const cases=JSON.parse(readFileSync(casesPath,"utf8")).cases, rows=JSON.parse(readFileSync(seedPath,"utf8")).results;
  console.log(JSON.stringify(runCase(cases[+index],rows[+index],+steps,+trials,+seed)));
}
