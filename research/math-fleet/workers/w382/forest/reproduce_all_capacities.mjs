import {createHash} from "node:crypto";
import {readFileSync, mkdirSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {gunzipSync} from "node:zlib";
import {geometricRows, compressCertificate} from "./compress_duals.mjs";
import {prefixGuards, enumerateGuardDomains, replayInCoordinates} from "./prefix_domains.mjs";

const output = process.argv[2];
if (!output) throw Error("usage: node reproduce_all_capacities.mjs OUTPUT_DIRECTORY");
const receipt = JSON.parse(readFileSync(new URL("all-capacities-comparison.json", import.meta.url)));
const source = gunzipSync(readFileSync(new URL("../erasures/spread21/physical-trees.jsonl.gz", import.meta.url)));
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
if (sha(source) !== receipt.source_trace) throw Error("original trace mismatch");
const original = source.toString("utf8").trim().split("\n").map(line => JSON.parse(line));
const rows = geometricRows(receipt.bounds);
const records = original.map(([mask,tree]) => [
  mask, compressCertificate(rows,mask,tree,21),
]);
const data = records.map(record => JSON.stringify(record)).join("\n")+"\n";
const archived = readFileSync(new URL("all-capacities21.jsonl", import.meta.url));
if (!archived.equals(Buffer.from(data)) || sha(data) !== receipt.compressed_sha256) {
  throw Error("compressed source mismatch");
}
const sampleReplay = replayInCoordinates(records.map(([mask,tree]) => ({mask,tree})),receipt.bounds);
if (JSON.stringify(sampleReplay) !== JSON.stringify(receipt.sample)) throw Error("sample replay mismatch");
const guards = records.map(([mask,tree],index) => ({
  index, source:mask, guards:prefixGuards(rows,tree,21),
}));
const domains = enumerateGuardDomains(guards,21);
const assignment = domains.masks.map((mask,index) => mask+" "+domains.assignments[index]+"\n").join("");
const expected = readFileSync(new URL("all-capacities-assignment.txt", import.meta.url));
if (!expected.equals(Buffer.from(assignment)) || sha(assignment) !== receipt.assignment_sha256) {
  throw Error("domain assignment mismatch");
}
const replay = replayInCoordinates(domains.masks.map((mask,index) => ({
  mask, tree:records[domains.assignments[index]][1],
})),receipt.bounds);
if (JSON.stringify(replay) !== JSON.stringify(receipt.expanded.replay)) throw Error("domain replay mismatch");
const primary = readFileSync(new URL("dual-domains-assignment.txt", import.meta.url),"utf8")
  .trim().split("\n").map(line => Number(line.split(" ")[0]));
const union = new Set([...primary,...domains.masks]);
if (union.size !== receipt.union) throw Error("domain union mismatch");
mkdirSync(output,{recursive:true});
writeFileSync(join(output,"all-capacities21.jsonl"),data);
writeFileSync(join(output,"all-capacities-assignment.txt"),assignment);
writeFileSync(join(output,"all-capacities-replay.json"),JSON.stringify({
  sample:sampleReplay,
  expanded:replay,
  union:union.size,
  compressed_sha256:sha(data),
  assignment_sha256:sha(assignment),
  byte_identical:true,
  complete_ordinary_lean:false,
},null,2)+"\n");
console.log(JSON.stringify({sample:sampleReplay.profiles,expanded:replay.profiles,union:union.size,byte_identical:true}));
