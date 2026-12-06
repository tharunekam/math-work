import { readFileSync } from "node:fs";

const rootId = 338;
const scale = 15360n;
const half = scale / 2n;

function readTree(path) {
  const raw = readFileSync(path, "utf8");
  // Read original integer policy masses exactly, including those above 2^53.
  return JSON.parse(raw.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g, '$1"$2"$3'))[rootId];
}

function checkLeaf(node, vertices, edges) {
  if (!Array.isArray(node.policies) || node.policies.length === 0) throw Error("empty policy");
  let totalMass = 0n;
  const costs = Array(55).fill(0n);
  for (const [mass, selectors] of node.policies) {
    if (!/^[1-9][0-9]*$/.test(String(mass)) || selectors.length !== 10) throw Error("invalid policy");
    const weight = BigInt(mass);
    totalMass += weight;
    const halves = vertices.map((vertex, i) => {
      const code = selectors[i];
      const pivot = Math.floor(code / 1024);
      const mask = code % 1024;
      if (!Number.isSafeInteger(code) || code < 0 || code >= 10240 || ((mask >> pivot) & 1)) {
        throw Error("invalid selector");
      }
      const selected = vertex.map((x, j) => (mask & (1 << j)) ? x : 0n);
      selected[pivot] = half - selected.reduce((sum, x) => sum + x, 0n);
      if (selected.some((x, j) => x < 0n || x > vertex[j])) throw Error("infeasible half");
      return selected;
    });
    let pair = 0;
    for (let i = 0; i < 10; i++) {
      for (let j = i; j < 10; j++) {
        let cost = 0n;
        for (const [u, v] of edges) {
          cost += halves[i][u] * halves[j][v] + halves[i][v] * halves[j][u];
        }
        costs[pair++] += weight * cost;
      }
    }
  }
  if (costs.some(cost => 25n * cost > totalMass * scale * scale)) throw Error("bound exceeded");
}

export function replay(tree, prior, poly, triangulation) {
  const edges = poly.graphs.find(graph => graph.key === poly.target).edges;
  const vertices = triangulation.simplices[rootId].map(i => poly.vertices[i].map(x => 256n * BigInt(x)));
  if (poly.scale !== 60 || vertices.length !== 10 || vertices.some(v => v.length !== 10 ||
      v.some(x => x < 0n) || v.reduce((sum, x) => sum + x, 0n) !== scale)) throw Error("bad root");
  const result = { positive: 0, pending: 0, priorPositive: 0, newPositive: 0, rows: 0,
    checks: 0, newSplits: 0, depth: 0 };
  const byDepth = new Map();
  function visit(node, old, simplex, depth) {
    result.depth = Math.max(depth, result.depth);
    if (node.policies) {
      if (old?.children) throw Error("lost a prior subdivision");
      if (old?.policies) {
        if (JSON.stringify(node.policies) !== JSON.stringify(old.policies)) throw Error("changed a prior policy");
        result.priorPositive++;
      } else result.newPositive++;
      checkLeaf(node, simplex, edges);
      result.rows += node.policies.length;
      result.checks += 55;
      result.positive++;
      byDepth.set(depth, (byDepth.get(depth) || 0) + 1);
      return;
    }
    if (old?.policies) throw Error("lost a prior positive leaf");
    if (!node.children) {
      if (old?.children || (!node.pending && typeof node.gap !== "number")) throw Error("invalid pending leaf");
      result.pending++;
      return;
    }
    const [i, j] = node.edge;
    if (node.children.length !== 2 || !Number.isInteger(i) || !Number.isInteger(j) ||
        i < 0 || i >= j || j >= simplex.length) throw Error("bad bisection");
    if (old?.children) {
      if (JSON.stringify(node.edge) !== JSON.stringify(old.edge)) throw Error("changed prior bisection");
    } else result.newSplits++;
    const mid = simplex[i].map((x, k) => {
      const twice = x + simplex[j][k];
      if (twice % 2n !== 0n) throw Error("inexact midpoint");
      return twice / 2n;
    });
    const left = simplex.slice(), right = simplex.slice();
    left[j] = mid;
    right[i] = mid;
    visit(node.children[0], old?.children?.[0], left, depth + 1);
    visit(node.children[1], old?.children?.[1], right, depth + 1);
  }
  visit(tree, prior, vertices, 0);
  let numerator = 0n;
  for (const [depth, count] of byDepth) numerator += BigInt(count) << BigInt(result.depth - depth);
  return { ...result, positiveVolume: numerator.toString(), volumeDenominator: (1n << BigInt(result.depth)).toString() };
}

if (process.argv.length !== 6) throw Error("usage: node replay.mjs prior.json candidate.json polytope.json triangulation.json");
console.log(JSON.stringify(replay(readTree(process.argv[3]), readTree(process.argv[2]),
  JSON.parse(readFileSync(process.argv[4], "utf8")), JSON.parse(readFileSync(process.argv[5], "utf8")))));
