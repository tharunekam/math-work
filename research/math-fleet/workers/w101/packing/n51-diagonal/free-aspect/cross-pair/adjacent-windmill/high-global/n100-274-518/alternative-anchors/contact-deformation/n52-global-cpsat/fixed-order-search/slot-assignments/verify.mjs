import { readFileSync } from "node:fs";
import { assignmentGeometry } from "./geometry.mjs";
import { solveOrientations } from "./orientations.mjs";
import { solveBoundedAssignments, countBoundedLabelPermutations } from "./bounded-assignments.mjs";
import { verifyPathCut } from "./path-cuts.mjs";

function readJson(relative) {
  return JSON.parse(readFileSync(new URL(relative, import.meta.url), "utf8"));
}

const geometry = assignmentGeometry();
const frozen = readJson("../skyline-frontiers-v4-6960000.json");
const certificate = readJson("./path-certificates.json");
const receipt = readJson("./finite-radius-results.json");
let constraints = 0;
let nodes = 0;

for (const row of certificate.models) {
  const { state } = frozen.entries.find(entry => entry.inventory === row.inventory);
  const layout = geometry.graph(state.hints, row.mode);
  for (const cut of row.cuts) {
    verifyPathCut(layout, cut.example, state.side, cut);
    constraints++;
  }
}

for (const row of receipt.completeModels) {
  const { state } = frozen.entries.find(entry => entry.inventory === row.inventory);
  const graph = geometry.graph(state.hints, row.mode);
  const labels = state.hints.map(tile => tile[0]);
  const rotations = state.hints.map(tile => tile[3] - tile[0]);
  const cuts = row.mode === 0 ? certificate.models.find(item => item.inventory === row.inventory).cuts : [];
  const actual = solveBoundedAssignments(graph, labels, labels, rotations, state.side, row.radius,
    solveOrientations, cuts, row.limit);
  if (actual.status !== "exhausted" || actual.stats.nodes !== row.stats.nodes) {
    throw Error("Failed recorded inventory " + row.inventory + " mode " + row.mode + " radius " + row.radius);
  }
  const expected = receipt.assignmentCounts.find(item => item.inventory === row.inventory);
  const count = countBoundedLabelPermutations(labels, row.radius);
  if (count !== (row.radius === 1 ? expected.one : expected.two)) throw Error("Wrong permutation count");
  nodes += actual.stats.nodes;
}

console.log(JSON.stringify({ verifiedPathCuts: constraints, exhaustedModels: receipt.completeModels.length, nodes }));
