import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { gunzipSync } from "node:zlib";
import { checkPiece } from "../check-piece.mjs";

const family = fileURLToPath(new URL("../", import.meta.url));
const primes = [];
for (let p = 2; p <= 149; p++) {
  if (primes.every(q => p % q !== 0)) primes.push(p);
}
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const hash = bytes => createHash("sha256").update(bytes).digest("hex");
function requireThat(test, message) {
  if (!test) throw new Error(message);
}
function prefixOK(fixed) {
  return Array.isArray(fixed) && fixed.length >= 5 && fixed.length <= primes.length &&
    fixed.every((r, i) => Number.isInteger(r) && r >= 0 && r < primes[i]);
}
function replayNode(node, fixed) {
  if (node.type === "weights") {
    requireThat(Array.isArray(node.sites) && node.sites.length, "empty weights");
    const sites = new Map();
    let total = 0n;
    for (const [s, w] of node.sites) {
      requireThat(Number.isInteger(s) && s >= 1 && s <= 432 && !sites.has(s) &&
        Number.isSafeInteger(w) && w > 0 &&
        fixed.every((r, i) => s % primes[i] !== r), "invalid weighted site");
      const weight = BigInt(w);
      sites.set(s, weight);
      total += weight;
    }
    let capacity = 0n;
    for (const p of primes.slice(fixed.length)) {
      const bins = Array(p).fill(0n);
      for (const [s, w] of sites) bins[s % p] += w;
      capacity += bins.reduce((a, b) => a > b ? a : b);
    }
    requireThat(total > capacity, "remaining classes can cover this mass");
    return 1;
  }
  const p = primes[fixed.length];
  requireThat(p !== undefined && node.prime === p &&
    Array.isArray(node.children) && node.children.length === p, "invalid disjunction");
  return node.children.reduce((sum, child, r) => sum + replayNode(child, [...fixed, r]), 0);
}

export function replayFrontier(data, index, profile) {
  requireThat(data.width === 432 && data.cutoff === 149 && data.index === index &&
    same(data.profile, profile), "incorrect frontier");
  const keys = new Set(Object.keys(data.subtrees));
  let leaves = 0;
  for (const [id, node] of Object.entries(data.subtrees)) {
    const fixed = id.split("/").map(Number);
    requireThat(prefixOK(fixed) && fixed.join("/") === id &&
      same(fixed.slice(0, 5), profile), "incorrect residue prefix");
    for (let n = 5; n < fixed.length; n++) {
      requireThat(!keys.has(fixed.slice(0, n).join("/")), "overlapping subtrees");
    }
    leaves += replayNode(node, fixed);
  }
  return {roots: keys.size, leaves};
}

function replayCover(data, index, profile) {
  requireThat(data.cutoff === 149 && data.length === 432 && data.index === index &&
    prefixOK(data.residues) && data.residues.length === primes.length &&
    same(data.residues.slice(0, 5), profile), "incorrect cover residues");
  for (let n = 1; n <= 432; n++) {
    requireThat(data.residues.some((r, i) => n % primes[i] === r), "uncovered site");
  }
  return {covered: 432, primes: primes.length};
}

function main(folder, ids) {
  const plan = JSON.parse(readFileSync(join(family, "plan-eleven.json")));
  const input = JSON.parse(readFileSync(join(family, "warm/sources.json")));
  const manifest = JSON.parse(readFileSync(join(folder, "records.json")));
  requireThat(Object.keys(manifest).length > 0, "no completed result or preserved frontier");
  const results = [];
  for (const [label, stats] of Object.entries(manifest)) {
    const idx = plan.representatives.indexOf(label);
    requireThat(ids.includes(idx), "unexpected residue profile");
    const fixed = [0, ...label.split("-").map(Number)];
    const frozen = input.find(row => row.index === idx);
    const original = readFileSync(join(family, "warm/frontier", label + ".json"));
    requireThat(hash(original) === frozen.sha256, "input identity differs");
    const frozenData = JSON.parse(original);
    const initial = replayFrontier(frozenData, idx, fixed);
    requireThat(initial.roots === frozen.roots && initial.leaves === frozen.leaves &&
      initial.roots === stats.loaded_subtrees && initial.leaves === stats.loaded_leaves,
      "input replay differs");
    requireThat([stats.certificate, stats.frontier, stats.counterexample].filter(Boolean).length === 1,
      "ambiguous result");
    const type = stats.certificate ? "complete" : stats.frontier ? "partial" : "cover";
    const suffix = {complete: ".json.gz", partial: ".partial.json.gz", cover: ".cover.json.gz"}[type];
    const expected = stats.certificate || stats.frontier || stats.counterexample;
    const packed = readFileSync(join(folder, label + suffix));
    const raw = gunzipSync(packed);
    requireThat(hash(packed) === expected.compressed_sha256 && hash(raw) === expected.sha256 &&
      raw.length === expected.bytes, "output identity differs");
    const data = JSON.parse(raw);
    let result;
    if (type === "partial") {
      result = replayFrontier(data, idx, fixed);
      requireThat(result.roots === stats.frontier_roots && result.leaves === stats.frontier_leaves &&
        !stats.complete, "partial totals differ");
      for (const id of Object.keys(frozenData.subtrees)) {
        const prefix = id.split("/");
        requireThat(prefix.some((_, n) => Object.hasOwn(data.subtrees, prefix.slice(0, n+1).join("/"))),
          "a previously certified subtree disappeared");
      }
    } else if (type === "complete") {
      requireThat(same(data.profile, fixed) && stats.complete, "incorrect class");
      result = checkPiece(data).proof;
      requireThat(result.leaves === stats.leaves, "complete totals differ");
    } else {
      result = replayCover(data, idx, fixed);
      requireThat(!stats.complete, "cover marked as obstruction");
    }
    results.push({index: idx, label, result: type, input: initial, replay: result, ...expected});
  }
  const report = {source_head: process.env.GITHUB_SHA, run: process.env.GITHUB_RUN_ID,
    independent_integer_replay: true, lean_checked: false, whole_upper_bound: false, results};
  writeFileSync(join(folder, "replay.json"), JSON.stringify(report, null, 2) + "\n");
  console.log("W843_INTEGER_REPLAY", JSON.stringify(report));
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  main(process.argv[2], process.argv[3].split(",").map(Number));
}
