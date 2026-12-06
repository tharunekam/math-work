import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {sequenceFloorplan} from "../n51-diagonal/sequence_pair_floorplan.mjs";

export function measureWindows(side, pieces) {
  const right = Math.max(...pieces.map(t => t[1] + t[3]));
  const top = Math.max(...pieces.map(t => t[2] + t[4]));
  const grid = new Uint8Array(right * top), labels = new Set();
  for (const [k, x, y, width, height] of pieces) {
    if (labels.has(k) || Math.min(width, height) !== k || Math.max(width, height) !== k + 1 ||
        ![k,x,y,width,height].every(Number.isSafeInteger) || k < 1 || x < 0 || y < 0)
      throw Error("Invalid coordinate or label");
    labels.add(k);
    for (let j = y; j < y + height; j++) for (let i = x; i < x + width; i++) {
      if (grid[right*j+i]++) throw Error("Rectangle interiors overlap");
    }
  }
  if (grid.reduce((a,b) => a+b, 0) !== side*side) throw Error("Inventory area differs");
  let best = {missing: Infinity};
  // Also test intermediate window origins when reviewing the final geometry.
  const rowSum = Array.from({length:top+1}, () => new Int32Array(right+1));
  for (let y=0; y<top; y++) for (let x=0; x<right; x++)
    rowSum[y+1][x+1] = grid[y*right+x] + rowSum[y][x+1] + rowSum[y+1][x] - rowSum[y][x];
  for(let y=0; y<=Math.max(0,top-side); y++) for(let x=0; x<=Math.max(0,right-side); x++) {
    const x1=Math.min(right,x+side), y1=Math.min(top,y+side);
    const inside=rowSum[y1][x1]-rowSum[y][x1]-rowSum[y1][x]+rowSum[y][x];
    if(side*side-inside<best.missing) best={missing:side*side-inside,x,y};
  }
  return {width:right,height:top,...best};
}

export function searchWindow(input, seed, steps, restarts) {
  const {side, labels, orders, coordinates} = input;
  const options={seed,steps,restarts,temperature:1.4,chainMoves:0.25,initialOrders:orders,
                 tileKind:"oblong",scoreByCoverage:true};
  const run=sequenceFloorplan(side, labels, coordinates, options);
  const before=measureWindows(side, coordinates), after=measureWindows(side, run.bestLayout);
  if(after.missing===0 && !run.full) throw Error("Complete window has a larger positive-area envelope");
  return {side,labels,seed,steps,restarts,before,after,orders:[run.bestA,run.bestB],
          orientations:run.bestF,coordinates:run.bestLayout,witness:after.missing===0};
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const [path,seed,steps,restarts]=process.argv.slice(2);
  console.log(JSON.stringify(searchWindow(JSON.parse(readFileSync(path,"utf8")), +seed, +steps, +restarts)));
}
