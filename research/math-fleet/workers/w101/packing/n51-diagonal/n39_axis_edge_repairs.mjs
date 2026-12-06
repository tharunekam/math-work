// Examine single-axis graph repairs of a square with one missing raw oblong.
// Coordinates, orientations, label assignment, and every perpendicular contact
// are free. Optional new interior levels must participate in both incoming
// and outgoing edges, because their total horizontal flow is positive.
import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {boardLevelGraph, fixedInventoryGraph} from "./fixed_inventory_level_graph.mjs";

export function editGraph(original, deletedEdges, newInterior, test) {
  if (deletedEdges !== 0 && deletedEdges !== 1) throw Error("deletion count");
  if (newInterior !== 0 && newInterior !== 1) throw Error("new level count");
  const oldCount = original.levels.length;
  const targetCount = oldCount + newInterior;
  const toId = ([u, v]) => u * targetCount + v;
  const fromId = id => [Math.floor(id / targetCount), id % targetCount];
  const seen = new Set();
  const stats = {attempted: 0, duplicate: 0, parallel: 0, disconnected: 0, tested: 0};
  if (newInterior && !deletedEdges) return stats;
  const slots = newInterior ? Array.from({length: oldCount - 1}, (_, i) => i + 1) : [-1];
  for (const slot of slots) {
    const shifted = original.edges.map(edge => edge.map(v => v + Number(slot >= 0 && v >= slot)));
    const initial = shifted.map(toId);
    const deletions = deletedEdges ? [...new Set(initial)] : [-1];
    for (const removed of deletions) {
      const remaining = initial.slice();
      if (removed >= 0) remaining.splice(remaining.indexOf(removed), 1);
      const counts = new Uint8Array(targetCount ** 2);
      for (const e of remaining) counts[e]++;
      function examine(added) {
        stats.attempted++;
        const all = remaining.concat(added).sort((a, b) => a - b);
        const used = Array(targetCount).fill(0);
        const outgoing = Array(targetCount).fill(0), incoming = Array(targetCount).fill(0);
        for (let j = 0; j < all.length; j++) {
          if (j >= 2 && all[j] === all[j - 2]) { stats.parallel++; return; }
          const [a, b] = fromId(all[j]);
          used[a] = used[b] = 1; outgoing[a]++; incoming[b]++;
        }
        if (!used[0] || !used[targetCount - 1] || used.some((on, i) =>
            on && ((i > 0 && !incoming[i]) || (i < targetCount - 1 && !outgoing[i])))) {
          stats.disconnected++; return;
        }
        const rank = [];
        let levels = 0;
        for (const flag of used) { rank.push(levels); levels += flag; }
        const edges = all.map(id => fromId(id).map(j => rank[j]));
        const key = String.fromCharCode(...edges.map(([a, b]) => 1 + 32 * a + b));
        if (seen.has(key)) { stats.duplicate++; return; }
        seen.add(key); stats.tested++;
        return test({levels, edges, removed, added, slot});
      }
      if (newInterior) {
        for (let a = 0; a < slot; a++) for (let b = slot + 1; b < targetCount; b++)
          if (examine([toId([a, slot]), toId([slot, b])])) return stats;
      } else {
        const possible = [];
        for (let a = 0; a < oldCount - 1; a++) for (let b = a + 1; b < oldCount; b++)
          if (counts[toId([a, b])] < 2) possible.push(toId([a, b]));
        for (let i = 0; i < possible.length; i++) {
          if (!deletedEdges) { if (examine([possible[i]])) return stats; continue; }
          for (let j = i; j < possible.length; j++)
            if (examine([possible[i], possible[j]])) return stats;
        }
      }
    }
  }
  return stats;
}

export function searchEditedGraph(original, side, labels, deletedEdges, newInterior) {
  const totals = {initialPrunes: {}, searchNodes: 0, coordinateVectors: 0, drawings: 0, drawingNodes: 0};
  let witness = null;
  const topology = editGraph(original, deletedEdges, newInterior, candidate => {
    const solution = fixedInventoryGraph(side, candidate.levels, candidate.edges, labels);
    const s = solution.stats;
    if (s.initialPrune) totals.initialPrunes[s.initialPrune] = (totals.initialPrunes[s.initialPrune] || 0) + 1;
    for (const field of ["searchNodes", "coordinateVectors", "drawings", "drawingNodes"]) totals[field] += s[field];
    if (solution.witness) witness = {candidate, tiles: solution.witness};
    return Boolean(solution.witness);
  });
  return {topology, totals, witness};
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [filename, hex, axis, del, add] = process.argv.slice(2);
  const {reference} = JSON.parse(readFileSync(filename, "utf8"));
  const first = BigInt("0x" + hex);
  const labels = Array.from({length: 39}, (_, i) => i + 1).filter(k => !(first & (1n << BigInt(k - 1))));
  const original = boardLevelGraph(reference.B, Number(axis));
  console.log(JSON.stringify(searchEditedGraph(original, 134, labels, Number(del), Number(add))));
}
