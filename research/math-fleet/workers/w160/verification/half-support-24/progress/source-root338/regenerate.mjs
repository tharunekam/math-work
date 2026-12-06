import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { transferCell } from "./reordered-donors.mjs";
import { partialSplitProbe } from "./partial-split-probe.mjs";

if (process.argv.length !== 13) {
  throw Error("usage: node generate338.mjs stock.mjs polytope.json triangulation.json prior338.json frontier338.json replacements338.json tree134.json tree133.json tree154.json tree512.json output.json");
}
const [sourcePath, polyPath, triPath, originalPath, frontierPath, replacementsPath, path134, path133, path154, path512, output] = process.argv.slice(2);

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
const prior = readTree(originalPath, 338);
const tree = readTree(frontierPath, 338);
const replacements = JSON.parse(readFileSync(replacementsPath, "utf8").replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g, '$1"$2"$3'));
for (const [path, next] of Object.entries(replacements)) {
  if (next.policies) install(at(tree, path), next);
}
const neighbors = [
  ...leaves(readTree(path134, 134), 134).certified,
  ...leaves(readTree(path133, 133), 133).certified,
  ...leaves(readTree(path154, 154), 154).certified,
  ...leaves(readTree(path512, 512), 512).certified
];
const getEngine = readVerifier(sourcePath);
for (let pass = 1; pass <= 16; pass++) {
  const current = leaves(tree, 338);
  if (!current.pending.length) break;
  const donors = current.certified.concat(neighbors);
  const updates = [];
  for (let part = 0; part < 6; part++) {
    const solver = getEngine(0, part, 6);
    for (let i = part; i < current.pending.length; i += 6) {
      const { path, points } = current.pending[i];
      const split = partialSplitProbe(points, path, edges, donors, transferCell, solver.policySearch, solver.checkLeaf, 8);
      if (split) updates.push([path, split]);
    }
  }
  for (const [path, next] of updates) install(at(tree, path), next);
  console.log(JSON.stringify({ pass, queried: current.pending.length, changed: updates.length, pending: leaves(tree, 338).pending.length }));
  if (!updates.length) break;
}
const final = getEngine(0, 0, 6).independent(338, tree, prior, poly, triangulation);
writeFileSync(output, JSON.stringify({ "338": tree }) + "\n");
console.log(JSON.stringify(final));
