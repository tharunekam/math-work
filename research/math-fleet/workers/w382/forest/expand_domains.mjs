import {createHash} from "node:crypto";
import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {geometricRows} from "./compress_duals.mjs";
import {prefixGuards, enumerateGuardDomains, replayInCoordinates} from "./prefix_domains.mjs";





const output = process.argv[2];
if (!output) throw Error("usage: node expand_domains.mjs OUTPUT_DIRECTORY");
const data = readFileSync(new URL("compressed21.jsonl", import.meta.url));
const original = JSON.parse(readFileSync(new URL("compressed21-receipt.json", import.meta.url)));
if (createHash("sha256").update(data).digest("hex") !== original.compressed_sha256) {
  throw Error("compressed input mismatch");
}
const records = data.toString("utf8").trim().split("\n").map(line => JSON.parse(line));
const rows = geometricRows();
const guards = records.map(([mask,tree],index) => ({
  index,
  source:mask,
  guards:prefixGuards(rows,tree,21),
}));
const result = enumerateGuardDomains(guards,21);
const assignment = result.masks.map((mask,index) => mask+" "+result.assignments[index]+"\n").join("");
const expected = readFileSync(new URL("dual-domains-assignment.txt", import.meta.url));
if (!expected.equals(Buffer.from(assignment))) throw Error("domain assignment mismatch");
const replay = replayInCoordinates(result.masks.map((mask,index) => ({
  mask,
  tree:records[result.assignments[index]][1],
})));
const archived = JSON.parse(readFileSync(new URL("dual-domains-receipt.json", import.meta.url)));
if (JSON.stringify(replay) !== JSON.stringify(archived.independent_physical_replay)) {
  throw Error("independent physical replay mismatch");
}
mkdirSync(output,{recursive:true});
writeFileSync(join(output,"guards.json"),JSON.stringify(guards)+"\n");
writeFileSync(join(output,"dual-domains-assignment.txt"),assignment);
writeFileSync(join(output,"domain-enumeration.json"),JSON.stringify(result.statistics,null,2)+"\n");
console.log(JSON.stringify({
  profiles:result.masks.length,
  incidences:result.incidences,
  nodes:result.statistics.reduce((total,row) => total+row.nodes,0),
  assignment_sha256:createHash("sha256").update(assignment).digest("hex"),
  byte_identical:true,
  independent_physical_replay:replay,
},null,2));
