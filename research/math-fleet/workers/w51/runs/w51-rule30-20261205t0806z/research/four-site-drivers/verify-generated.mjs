import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const census = JSON.parse(readFileSync(new URL("./word-trees.json", import.meta.url), "utf8"));
const leafBudget = 60000;
const pageBudget = 220000;
const leaves = [];
const joins = [];
const rootProofs = [];
let number = 0;

function declaration(list, type, proof, cost) {
  const id = "cert" + String(++number).padStart(4, "0");
  list.push({ id, type, proof, cost });
  return id;
}

function firstWitness(seed, p, z, cap) {
  let row = seed;
  for (let t = 0; t < cap; t++) {
    const on = (z >>> (t % p)) & 1;
    const next = (z >>> ((t + 1) % p)) & 1;
    if (on && Number(row & 1n) === next) return t;
    row = (row >> 1n) ^ (row | ((row << 1n) | BigInt(on)));
  }
  throw new Error("No witness for a generated ground certificate");
}

function tree(p, z, cap, remaining, seed, low) {
  const age = firstWitness(seed, p, z, cap);
  const branches = [];
  if (remaining > 0) {
    for (let j = low; j <= age; j++) {
      branches.push(tree(p, z, cap, remaining - 1, seed + (1n << BigInt(j)), j + 1));
    }
  }
  const cost = age + 1 + branches.reduce((sum, b) => sum + b.cost, 0);
  return { p, z, cap, remaining, seed, low, age, branches, cost };
}

function node(t) {
  const { p, z, cap, remaining, seed, low, age, branches, cost } = t;
  const goal = `W51.ForcedSparseSeed.check ${p} ${z} ${cap} ${remaining} ${seed} ${low}=true`;
  if (cost <= leafBudget) return declaration(leaves, goal, "by decide +kernel", cost);
  assert(remaining > 0);
  const family = `children ${p} ${z} ${cap} ${remaining - 1} ${seed} ${low}`;
  const subproof = interval(family, 0, branches);
  const proof = `grow ${p} ${z} ${cap} ${remaining - 1} ${seed} ${low} ${age} (by decide +kernel) ${subproof}`;
  return declaration(joins, goal, proof, age + 1);
}

function interval(family, start, children) {
  const cost = children.reduce((sum, child) => sum + child.cost, 0);
  const length = children.length;
  const goal = `band (${family}) ${start} ${length}=true`;
  if (cost <= leafBudget) return declaration(leaves, goal, "by decide +kernel", cost);
  if (length === 1) {
    const child = node(children[0]);
    return declaration(joins, goal, `single (${family}) ${start} ${child}`, 0);
  }
  let split = 0;
  let weight = 0;
  do { weight += children[split++].cost; }
  while (split + 1 < length && weight < cost / 2);
  const first = interval(family, start, children.slice(0, split));
  const second = interval(family, start + split, children.slice(split));
  const proof = `join_bands (${family}) ${start} ${split} ${length - split} ${first} ${second}`;
  return declaration(joins, goal, proof, 0);
}

for (const entry of census) {
  const p = entry.period;
  const cap = entry.maximum + 1;
  const words = entry.words.map(word => {
    const result = tree(p, word.word, cap, 4, 0n, 0);
    assert.equal(result.cost, word.nodes + word.updates);
    return result;
  });
  rootProofs.push(interval(`roots ${p} ${cap}`, 1, words));
}

const pages = [];
let page = [];
let ticks = 0;
for (const leaf of leaves) {
  if (page.length && ticks + leaf.cost > pageBudget) {
    pages.push(page);
    page = [];
    ticks = 0;
  }
  page.push(leaf);
  ticks += leaf.cost;
}
if (page.length) pages.push(page);

function header(imports) {
  return imports.map(n => "import " + n).join("\n") +
    "\n\nnamespace W51.SparseFour\nset_option maxRecDepth 400000\nset_option maxHeartbeats 0\n\n";
}

function theorem(d) {
  return "theorem " + d.id + " : " + d.type + " := " + d.proof + "\n";
}

function verifyFile(name, expected) {
  assert.equal(readFileSync(new URL("./" + name + ".lean", import.meta.url), "utf8"), expected);
}

const names = pages.map((_, i) => "W51SparseFourPage" + String(i).padStart(3, "0"));
pages.forEach((group, i) => {
  // The independent calibration already checks periods one through three.
  const used = i === 0 ? group.filter(d => !["cert0001", "cert0002", "cert0003"].includes(d.id)) : group;
  const dependency = i === 0 ? "W51SparseFourCalibration" : "W51SparseFourGlue";
  const source = header([dependency]) + used.map(theorem).join("\n") + "\n" +
    used.map(d => "#print axioms " + d.id).join("\n") + "\nend W51.SparseFour\n";
  verifyFile(names[i], source);
});
const lines = joins.map(theorem);
for (let i = 0; i < census.length; i++) {
  const q = census[i];
  lines.push(`theorem period${i + 1} : band (roots ${i + 1} ${q.maximum + 1}) 1 ${q.words.length}=true := ${rootProofs[i]}\n`);
}
const assembly = header(names) + lines.join("\n") + "\n" +
  rootProofs.map((_, i) => "#print axioms period" + (i + 1)).join("\n") + "\nend W51.SparseFour\n";
verifyFile("W51SparseFourBanks", assembly);
console.log(JSON.stringify({ pages: pages.length, leafProofs: leaves.length, compositionSteps: joins.length }));
