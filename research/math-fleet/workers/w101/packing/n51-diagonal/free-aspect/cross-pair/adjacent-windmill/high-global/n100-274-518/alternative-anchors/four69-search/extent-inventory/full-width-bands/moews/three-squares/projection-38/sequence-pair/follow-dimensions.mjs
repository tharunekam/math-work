import {readFileSync} from "node:fs";
import {arrangeOblongs} from "../../../../../arrange-oblongs.mjs";
import {cycleNeighborhood} from "../../../../../cycle-neighborhood.mjs";
import {buildContactDags} from "../../../../../build-contact-dags.mjs";

function applyCycle(tiles, change, options, buildContactDags) {
  const {order,ds} = buildContactDags(tiles,options);
  const labels=tiles.map(tile=>tile[0]), rotations=tiles.map(tile=>Number(tile[3]>tile[4]));
  const prior=change.map(i=>labels[i]);
  change.forEach((i,j)=>{ labels[i]=prior[(j+1)%change.length]; });
  const origins=[new Int32Array(tiles.length),new Int32Array(tiles.length)];
  const sizes=[[],[]], D=options.denominator ?? 1, E=options.numerator ?? D;
  for (let axis=0; axis<2; axis++) {
    const {starts,p}=ds[axis], ends=new Int32Array(tiles.length);
    order[axis].forEach((index,rank)=>{
      let low=0;
      for(let j=starts[rank];j<starts[rank+1];j++) low=Math.max(low,ends[p[j]]);
      origins[axis][index]=low;
      sizes[axis][index]=D*labels[index]+E*(axis?1-rotations[index]:rotations[index]);
      ends[index]=low+sizes[axis][index];
    });
  }
  return tiles.map((_,i)=>[labels[i],origins[0][i]/D,origins[1][i]/D,sizes[0][i]/D,sizes[1][i]/D]);
}

function followDimensions(seedBoard, options, arrangeOblongs, cycleNeighborhood, buildContactDags, applyCycle) {
  const side = options.side ?? 376;
  const denominator = 32;
  const stages = options.stages ?? [0, 8, 16, 20, 24, 26, 28, 29, 30, 31, 32];
  let bestFractional = null, maximumScale = -1, closest = null;
  const passes = [];
  for (let run = 0; run < options.runs; run++) {
    const start = options.startRun ?? 0, r = run + start;
    let board = maximumScale >= 0 && r % 3 !== 0 ? bestFractional : seedBoard;
    const steps = [];
    for (const numerator of stages) {
      let packed = arrangeOblongs(board, {side, numerator, denominator, seed: (options.seed ?? 97019) + r*1747 + numerator*199, iterations: options.iterations ?? 1300, candidates: 13, noise: 50+40*(r%5)});
      steps.push([numerator,...packed.extents]);
      if(numerator===32 && (!closest || packed.score < closest.score)) closest = packed;
      if (packed.extents.some(x => x > side)) break;
      board = packed.board;
      if (numerator === denominator) return {success: board, maximumScale: numerator, passes: [...passes, steps], closest};
      if (numerator > maximumScale) {maximumScale = numerator; bestFractional = board;}
      if (numerator >= 16 && r % 4 !== 0) {
        const cycleOptions = {side, numerator, denominator, seed: (options.seed ?? 97019) + r*1747 + numerator*199, range:14, limit:90};
        const moves = cycleNeighborhood(board, cycleOptions).feasibleMoves;
        if (moves.length) board = applyCycle(board, moves[(r*29 + numerator*11) % moves.length].change, cycleOptions, buildContactDags);
      }
    }
    passes.push(steps);
  }
  return {success:null, maximumScale, bestFractional, passes, closest};
}

const input = JSON.parse(readFileSync(new URL("./dimension-seed-44.json",import.meta.url),"utf8"));
const result = followDimensions(input.board,input.options,arrangeOblongs,cycleNeighborhood,buildContactDags,applyCycle);
if (JSON.stringify(result.success) !== JSON.stringify(input.expectedEndpoint)) throw Error("failed to reproduce the published integer witness");
console.log(JSON.stringify({passes:result.passes.length, lastPass:result.passes.at(-1), endpoint:result.success}));
