// A one-level split allows existing rectangles at a contact to end at different
// heights, or start at different heights, while adding one missing rectangle.
// The two coordinate axes are treated independently.
import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {boardLevelGraph, fixedInventoryGraph} from "./fixed_inventory_level_graph.mjs";

export function visitSplitEdits(original, test) {
  const V = original.levels.length + 1, seen = new Set();
  const stats = {assignments:0, admissible:0, duplicate:0, solvedGraph:0};
  for (let split = 1; split < V - 2; split++) {
    const incident = original.edges.flatMap(([a,b], e) => a === split || b === split ? [e] : []);
    if (incident.length >= 30) throw Error("Excessive degree for exact subset enumeration");
    for (let bits = 0; bits < 2 ** incident.length; bits++) {
      stats.assignments++;
      const lift = new Uint8Array(original.edges.length);
      incident.forEach((e, i) => { lift[e] = (bits >>> i) & 1; });
      const edges = original.edges.map((edge, e) => edge.map(v =>
        v < split ? v : v > split ? v + 1 : v + lift[e]));
      const incoming = new Uint16Array(V), outgoing = new Uint16Array(V);
      const multiplicity = new Uint8Array(V * V);
      for (const [left, right] of edges) {
        outgoing[left]++; incoming[right]++; multiplicity[left * V + right]++;
      }
      if (multiplicity.some(count => count > 2)) continue;
      const needStart = [], needEnd = [];
      for (let j = 0; j < V; j++) {
        if (j < V - 1 && !outgoing[j]) needStart.push(j);
        if (j > 0 && !incoming[j]) needEnd.push(j);
      }
      if (needStart.length > 1 || needEnd.length > 1) continue;
      for (let left = 0; left < V - 1; left++) {
        if (needStart.length && needStart[0] !== left) continue;
        for (let right = left + 1; right < V; right++) {
          if ((needEnd.length && needEnd[0] !== right) || multiplicity[left * V + right] >= 2) continue;
          stats.admissible++;
          const candidate = edges.concat([[left, right]]).sort((a,b) => a[0]-b[0] || a[1]-b[1]);
          const key = String.fromCharCode(...candidate.map(([a,b]) => a * 32 + b + 1));
          if (seen.has(key)) {stats.duplicate++; continue;}
          seen.add(key); stats.solvedGraph++;
          if (test({levels: V, edges: candidate, split, assignment:bits, added:[left,right]})) return stats;
        }
      }
    }
  }
  return stats;
}

export function solveSplitEdits(original, side, labels) {
  let witness = null;
  const totals = {prunes:{}, searchNodes:0, vectors:0, drawings:0, drawingNodes:0};
  const topology = visitSplitEdits(original, candidate => {
    const result = fixedInventoryGraph(side, candidate.levels, candidate.edges, labels);
    const s = result.stats;
    if (s.initialPrune) totals.prunes[s.initialPrune] = 1 + (totals.prunes[s.initialPrune] ?? 0);
    totals.searchNodes += s.searchNodes; totals.vectors += s.coordinateVectors;
    totals.drawings += s.drawings; totals.drawingNodes += s.drawingNodes;
    if (result.witness) witness = {candidate, tiles:result.witness};
    return Boolean(witness);
  });
  return {topology, totals, witness};
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [file,hex,axis] = process.argv.slice(2);
  const reference = JSON.parse(readFileSync(file, "utf8")).reference;
  const mask = BigInt("0x" + hex);
  const labels = Array.from({length:39}, (_,i) => i+1).filter(k => !(mask & (1n << BigInt(k-1))));
  console.log(JSON.stringify(solveSplitEdits(boardLevelGraph(reference.B, Number(axis)),134,labels)));
}
