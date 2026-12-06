import {enumerateLevelGraphs} from "../paired-complements/minimum_domino_order.mjs";
import {recoverCoordinates} from "./rectangle_interval_squares.mjs";
import {solveOblongGraph} from "./raw_oblong_level_graphs.mjs";
import {fileURLToPath} from "node:url";
import {writeFileSync} from "node:fs";

export function hasStraightCut(width, height, tiles) {
  for (const [offset, span, max] of [[1,3,width],[2,4,height]]) {
    const ends = new Set(tiles.map(t => t[offset] + t[span]));
    for (const cut of ends) {
      if (cut < max && tiles.every(t => t[offset] >= cut || t[offset] + t[span] <= cut)) return true;
    }
  }
  return false;
}

// A rectangle lacking a full horizontal cut needs a straddling edge at
// every internal level. Its upper and lower sides must each meet two tiles.
export function primeRectangles(order, maxLabel, maxDimension, onlyLevel=null, minimumIncluded=1, eligibleLabels=null) {
  const stats = {graphs:0, candidates:0, degenerateGraphs:0, orientations:0,
    affineOrientations:0, largestExceptional:0, unbounded:[], distinctIntegral:0,
    drawings:0, drawingNodes:0, fullCuts:0};
  const byInventory = new Map();
  enumerateLevelGraphs(order, (count, edges) => {
    stats.graphs++;
    const top = count - 1;
    if (edges.filter(e => e[0] === 0).length < 2 || edges.filter(e => e[1] === top).length < 2) return;
    for (let i = 1; i < top; i++)
      if (!edges.some(([a,b]) => a < i && i < b)) return;
    stats.candidates++;
    solveOblongGraph(count, edges, maxLabel, ({side:width, height, strips}) => {
      if(!strips.some(([k])=>k>=minimumIncluded)||eligibleLabels&&strips.some(([k])=>!eligibleLabels.has(k)))return;
      const mask = strips.reduce((bits,[k]) => bits | (1n << BigInt(k-1)), 0n).toString(16);
      const key = [width,height,mask].join("/");
      if (byInventory.has(key)) return;
      const [tiles, nodes] = recoverCoordinates(width, height, strips);
      stats.drawings++;
      stats.drawingNodes += nodes;
      if (!tiles) return;
      if (hasStraightCut(width, height, tiles)) { stats.fullCuts++; return; }
      byInventory.set(key, {width,height,mask,tiles});
    }, stats, 0, maxDimension, 1, true);
  }, onlyLevel);
  return {order, maxLabel, maxDimension, onlyLevel, stats, positives:[...byInventory.values()]};
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [order, maxLabel, maxDimension, filename, level] = process.argv.slice(2);
  const answer = primeRectangles(+order,+maxLabel,+maxDimension,level === undefined ? null : +level);
  writeFileSync(filename, JSON.stringify(answer)+"\n");
}
