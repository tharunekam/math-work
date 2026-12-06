import {createHash} from "node:crypto";
import {readdirSync, readFileSync} from "node:fs";
import {weightedTree} from "../../finite-next/generate-priced.mjs";

const root = new URL("./", import.meta.url);
const read = path => readFileSync(new URL(path, root), "utf8");
const hash = raw => createHash("sha256").update(raw).digest("hex");
const witness = JSON.parse(read("../witness139.json"));
const receipts = readdirSync(new URL("receipts/", root)).sort()
  .flatMap(name => JSON.parse(read("receipts/" + name)).unit_reports);
const records = new Map(receipts.map(row => [row.fixed_residues.slice(4).join("-"), row]));
if (records.size !== 35 || receipts.length !== records.size) throw Error("missing or duplicate partial root");

function translate(node, offset) {
  if (node.type === "weights") {
    return {type: "weights", sites: node.sites.map(([n, w]) => [n + offset, w]).sort((a, b) => a[0] - b[0])};
  }
  const prime = node.prime;
  return {prime, children: Array.from({length: prime}, (_, r) =>
    translate(node.children[((r - offset) % prime + prime) % prime], offset))};
}

function project(file, residues) {
  let node = JSON.parse(read("../pieces/" + file + ".json")).tree;
  for (let i = 0; i < residues.length; i++) {
    const prime = witness.primes[4 + i], residue = residues[i];
    if (node.type === "weights") {
      node = {type: "weights", sites: node.sites.filter(([n]) => n % prime !== residue)};
    } else if (node.prime === prime) {
      node = node.children[residue];
    } else {
      throw Error("original tree omitted an expected prime");
    }
  }
  return node;
}

function regenerate(fixed) {
  const [a, b] = fixed.slice(4);
  if (a === 6 && b === undefined) return translate(project("02-4", [8]), -2);
  if (a === 10 && b === undefined) return translate(project("01-5", [6]), 4);
  if ((a === 0 || a === 3) && b === 1) return translate(project("01-5", [a === 0 ? 7 : 10, 10]), 4);
  const sites = Array.from({length: witness.length + 1}, (_, i) => i + 1)
    .filter(n => fixed.every((r, i) => n % witness.primes[i] !== r));
  return weightedTree(sites, witness.primes.slice(fixed.length));
}

const flags = process.argv.slice(2);
if (flags.length > 1 || flags.some(x => x !== "--regenerate")) throw Error("expected an optional --regenerate");
const consumed = new Set();
function checked(...key) {
  const label = key.join("-"), report = records.get(label);
  if (!report || consumed.has(label)) throw Error("missing or repeated residue subcase " + label);
  consumed.add(label);
  const fixed = [0, 1, 0, 2, ...key];
  if (report.fixed_residues.join() !== fixed.join() || report.proof.least_margin < 1) throw Error("wrong proof scope");
  const file = read(label + ".json");
  if (!file.endsWith("\n") || file.length !== report.bytes + 1) throw Error("corrupt length");
  const raw = file.slice(0, -1);
  if (hash(raw) !== report.sha256) throw Error("corrupt certificate");
  if (flags.length && JSON.stringify(regenerate(fixed)) !== raw) throw Error("regenerated source differs");
  return JSON.parse(raw);
}

const tree = {prime: 11, children: Array.from({length: 11}, (_, r) =>
  r === 0 || r === 3 ? {prime: 13, children: Array.from({length: 13}, (_, s) => checked(r, s))} : checked(r))};
if (consumed.size !== 35) throw Error("incomplete certificate");
process.stdout.write(JSON.stringify({cutoff: 139, length: 414, profile: [0, 1, 0, 2], tree}) + "\n");
