import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { checkPiece } from "../check-piece.mjs";
import { interiorWeights } from "./interior-weights.mjs";
import { replayFrontier } from "./recheck.mjs";

const [indexText, secondsText, directory, ...resume] = process.argv.slice(2);
const index = Number(indexText);
const seconds = Number(secondsText);
const plan = JSON.parse(readFileSync(new URL("../plan-eleven.json", import.meta.url)));
if (!Number.isInteger(index) || index < 0 || index >= plan.representatives.length ||
    !Number.isFinite(seconds) || seconds <= 0 || !directory) {
  throw new Error("expected a plan index, positive time budget, output folder, and optional partial JSON files");
}
const primes = [];
for (let p = 2; p <= 149; p++) {
  if (primes.every(q => p % q !== 0)) primes.push(p);
}
const label = plan.representatives[index];
const profile = [0, ...label.split("-").map(Number)];
const initial = Array.from({length: 432}, (_, i) => i + 1)
  .filter(n => profile.every((r, i) => n % primes[i] !== r));
const out = resolve(directory);
mkdirSync(out, {recursive: true});
const deadline = performance.now() + seconds * 1000;
const known = new Map();
const noLeaf = new Set();
for (const path of resume) {
  const original = JSON.parse(readFileSync(path));
  replayFrontier(original, index, profile);
  for (const [key, subtree] of Object.entries(original.subtrees)) known.set(key, subtree);
}
const budget = Symbol("budget");
let fullCover = null;
let proposals = 0;
function visit(fixed, sites, stopTime) {
  const key = fixed.join("/");
  if (known.has(key)) return known.get(key);
  if (performance.now() >= stopTime) throw budget;
  if (!sites.length) {
    fullCover = [...fixed, ...primes.slice(fixed.length).map(() => 0)];
    for (let n = 1; n <= 432; n++) {
      if (!fullCover.some((r, i) => n % primes[i] === r)) throw new Error("invalid cover");
    }
    throw budget;
  }
  if (!noLeaf.has(key)) {
    proposals++;
    const leaf = interiorWeights(sites, primes.slice(fixed.length));
    if (leaf) {
      known.set(key, leaf);
      return leaf;
    }
    noLeaf.add(key);
  }
  const prime = primes[fixed.length];
  if (prime === undefined) throw new Error("a nonempty site set must have a uniform obstruction with no primes left");
  const children = [];
  for (let residue = 0; residue < prime; residue++) {
    children.push(visit([...fixed, residue], sites.filter(n => n % prime !== residue), stopTime));
  }
  const root = {prime, children};
  for (let residue = 0; residue < prime; residue++) known.delete([...fixed, residue].join("/"));
  known.set(key, root);
  return root;
}
const children = Array(13);
do {
  for (let r = 0; r < 13 && !fullCover && performance.now() < deadline; r++) {
    if (children[r]) continue;
    try {
      children[r] = visit([...profile, r], initial.filter(n => n % 13 !== r),
        Math.min(deadline, performance.now() + 8500));
    } catch (e) {
      if (e !== budget) throw e;
    }
  }
} while (!fullCover && !Array.from(children).every(Boolean) && performance.now() < deadline);

const save = (suffix, data) => writeFileSync(join(out, label + suffix), JSON.stringify(data) + "\n");
if (fullCover) {
  save(".cover.json", {index, cutoff: 149, length: 432, residues: fullCover});
  console.log(JSON.stringify({index, label, proposals, cover: true, lean_checked: false}));
} else if (Array.from(children).every(Boolean)) {
  const result = {cutoff: 149, length: 432, profile, tree: {prime: 13, children}};
  const audit = checkPiece(result);
  save(".json", result);
  console.log(JSON.stringify({index, label, proposals, integer_proof: audit, lean_checked: false}));
} else {
  const subtrees = {};
  for (const [key, subtree] of known) {
    const prefix = key.split("/");
    if (!prefix.some((_, i) => i + 1 < prefix.length && known.has(prefix.slice(0, i + 1).join("/")))) {
      subtrees[key] = subtree;
    }
  }
  const partial = {index, cutoff: 149, width: 432, profile, subtrees};
  const audit = replayFrontier(partial, index, profile);
  save(".partial.json", partial);
  console.log(JSON.stringify({index, label, proposals, partial: audit, lean_checked: false}));
}
