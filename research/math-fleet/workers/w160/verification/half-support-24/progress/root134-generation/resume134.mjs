import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { transferCell } from "./reordered-donors.mjs";
import { splitProbe } from "./split-probe.mjs";

const usage = "node resume134.mjs source.mjs polytope.json triangulation.json prior134.json donor133.json initial134.json firstPass finalPass output.json";
if (process.argv.length !== 11) throw Error(usage);
const [sourcePath, polyPath, triPath, originalPath, donorPath, initialPath, from, through, output] = process.argv.slice(2);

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
const prior = readTree(originalPath, 134);
const donor = leaves(readTree(donorPath, 133), 133).certified;
const tree = readTree(initialPath, 134);
const getEngine = readVerifier(sourcePath);
const parts = 6;

for (let pass = Number(from); pass <= Number(through); pass++) {
  const offset = pass - 1;
  const pending = leaves(tree, 134).pending;
  const updates = [];
  for (let part = 0; part < parts; part++) {
    const local = JSON.parse(JSON.stringify(tree));
    const engine = getEngine(offset, part, parts);
    engine.searchWithNeighbors(134, local, 1, pass >= 6 ? 80 : 72, poly, triangulation, prior);
    for (let k = part; k < pending.length; k += parts) {
      const path = pending[k].path;
      updates.push([path, at(local, path)]);
    }
  }
  for (const [path, next] of updates) install(at(tree, path), next);
  const current = leaves(tree, 134);
  const candidates = current.certified.concat(donor);
  for (const [index, cell] of current.pending.entries()) {
    const { policySearch, checkLeaf } = getEngine(offset, index % parts, parts);
    const policies = transferCell(cell.points, cell.path, edges, candidates, policySearch, checkLeaf);
    if (policies) install(cell.node, { policies });
  }
  if (pass === 7) {
    const finalLeaves = leaves(tree, 134);
    const donors = finalLeaves.certified.concat(donor);
    for (const [index, cell] of finalLeaves.pending.entries()) {
      const { policySearch, checkLeaf } = getEngine(offset, index % parts, parts);
      const split = splitProbe(cell.points, cell.path, edges, donors, transferCell, policySearch, checkLeaf);
      if (split) install(cell.node, split);
    }
  }
  const remaining = leaves(tree, 134).pending.length;
  const verdict = remaining ? null : getEngine(offset, 0, parts).independent(134, tree, prior, poly, triangulation);
  writeFileSync(output, JSON.stringify({ "134": tree }) + "\n");
  console.log(JSON.stringify({ pass, remaining, verdict }));
  if (verdict) break;
}
