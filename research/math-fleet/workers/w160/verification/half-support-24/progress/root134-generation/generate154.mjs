import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { transferCell } from "./reordered-donors.mjs";
import { splitProbe } from "./split-probe.mjs";
import { partialSplitProbe } from "./partial-split-probe.mjs";

if (process.argv.length !== 9) {
  throw Error("usage: node generate154.mjs stock.mjs polytope.json triangulation.json prior154.json tree134.json tree133.json output.json");
}
const [sourcePath, polyPath, triPath, originalPath, path134, path133, output] = process.argv.slice(2);

function readTree(path, root) {
  const raw = readFileSync(path, "utf8");
  return JSON.parse(raw.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g, '$1"$2"$3'))[root];
}

function readVerifier(path) {
  const source = readFileSync(path, "utf8");
  const sha = createHash("sha1").update("blob " + Buffer.byteLength(source) + "\0").update(source).digest("hex");
  if (sha !== "8fc41182795da10d1dfcb72b112a30393c3e791a") throw Error("unexpected pricing source");
  const engine = source.split("if (process.argv")[0].replace(/^import[^\n]*\n/gm, "")
    .replaceAll("export function", "function")
    .replace("for(let pass=0;pass<rounds;pass++)", "for(let pass=offset;pass<offset+rounds;pass++)")
    .replace("for(const {t,p,path} of todo)", "for(const {t,p,path} of todo.filter((_,i)=>i%parts===part))");
  return new Function("offset", "part", "parts", engine +
    "\nreturn { searchWithNeighbors, policySearch, checkLeaf, independent }");
}

function leaves(tree, root) {
  const certified = [], pending = [];
  function visit(node, points, path) {
    if (node.policies) {
      certified.push({ points, codes: node.policies.map(row => row[1]) });
    } else if (node.children) {
      const [i, j] = node.edge;
      const midpoint = points[i].map((x, k) => (x + points[j][k]) / 2);
      const left = points.slice(), right = points.slice();
      left[j] = midpoint;
      right[i] = midpoint;
      visit(node.children[0], left, path + "0");
      visit(node.children[1], right, path + "1");
    } else {
      pending.push({ node, points, path });
    }
  }
  const points = triangulation.simplices[root].map(i => poly.vertices[i].map(x => 256 * x));
  visit(tree, points, "");
  return { certified, pending };
}

function at(tree, path) {
  for (const direction of path) tree = tree.children[Number(direction)];
  return tree;
}

function install(node, next) {
  if (node.policies || node.children) throw Error("conflicting subtree");
  for (const key of Object.keys(node)) delete node[key];
  Object.assign(node, next);
}


const poly = JSON.parse(readFileSync(polyPath, "utf8"));
const triangulation = JSON.parse(readFileSync(triPath, "utf8"));
const edges = poly.graphs.find(g => g.key === poly.target).edges;
const prior = readTree(originalPath, 154);
const donor134 = leaves(readTree(path134, 134), 134).certified;
const donor133 = leaves(readTree(path133, 133), 133).certified;
const tree = JSON.parse(JSON.stringify(prior));
const engine = readVerifier(sourcePath);
const parts = 6;
const plan = ["direct", "complete split", "ordinary", "direct", "partial split", "partial split", "partial split"];
let round = 0;

for (const stage of plan) {
  const current = leaves(tree, 154);
  const donors = current.certified.concat(donor134, donor133);
  const updates = [];
  for (let part = 0; part < parts; part++) {
    const solver = engine(round, part, parts);
    if (stage === "ordinary") {
      const local = JSON.parse(JSON.stringify(tree));
      solver.searchWithNeighbors(154, local, 1, 72, poly, triangulation, prior);
      for (let k = part; k < current.pending.length; k += parts) {
        const path = current.pending[k].path;
        updates.push([path, at(local, path)]);
      }
      continue;
    }
    for (let k = part; k < current.pending.length; k += parts) {
      const { points, path } = current.pending[k];
      if (stage === "direct") {
        const policies = transferCell(points, path, edges, donors, solver.policySearch, solver.checkLeaf, 3);
        if (policies) updates.push([path, { policies }]);
      } else {
        const complete = stage === "complete split";
        const probe = complete ? splitProbe : partialSplitProbe;
        const next = probe(points, path, edges, donors, transferCell, solver.policySearch, solver.checkLeaf, complete ? 6 : 8);
        if (next) updates.push([path, next]);
      }
    }
  }
  for (const [path, next] of updates) install(at(tree, path), next);
  if (stage === "ordinary") round++;
  console.log(JSON.stringify({ stage, queried: current.pending.length, changed: updates.length, pending: leaves(tree, 154).pending.length }));
}
const final = engine(0, 0, parts).independent(154, tree, prior, poly, triangulation);
writeFileSync(output, JSON.stringify({ "154": tree }) + "\n");
console.log(JSON.stringify(final));
