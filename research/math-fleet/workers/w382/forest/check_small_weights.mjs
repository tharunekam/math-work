/** Reproduce the smaller coefficient vectors and independently replay every inequality. */
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {geometricRows} from "./compress_duals.mjs";
import {enumerateGuardDomains, prefixGuards, replayInCoordinates} from "./prefix_domains.mjs";
import {reduceCertificate} from "./small_duals.mjs";

const read = name => readFileSync(new URL(name, import.meta.url));
const raw = read("compressed21.jsonl");
const old = JSON.parse(read("compressed21-receipt.json"));
const info = JSON.parse(read("small-weights21.json"));
const sha = data => createHash("sha256").update(data).digest("hex");
assert.equal(sha(raw), old.compressed_sha256);
const rows = geometricRows();
const reduced = raw.toString("utf8").trim().split("\n").map(line => {
  const [mask, tree] = JSON.parse(line);
  return [mask, reduceCertificate(rows, mask, tree)];
});
const data = reduced.map(record => JSON.stringify(record)).join("\n") + "\n";
assert.equal(sha(data), info.sha256);
assert(read("small-weights21.jsonl").equals(Buffer.from(data)));
const replay = replayInCoordinates(reduced.map(([mask, tree]) => ({mask, tree})));
assert.deepEqual(replay, info.independent_integer_replay);
console.log(JSON.stringify(replay));

const domain = JSON.parse(read("small-domains21.json"));
const assigned = read("small-domains21.tsv");
assert.equal(sha(assigned), domain.assignment_sha256);
const pairs = assigned.toString("utf8").trim().split("\n").map(line => line.split(" ").map(Number));
const recomputed = enumerateGuardDomains(reduced.map(([source, tree], index) => ({
  index, source, guards: prefixGuards(rows, tree, 21),
})), 21);
assert.deepEqual(recomputed.masks.map((w,i) => [w,recomputed.assignments[i]]), pairs);
assert.deepEqual(replayInCoordinates(pairs.map(([mask,i]) => ({mask, tree: reduced[i][1]}))),
                 domain.independent_integer_replay);
