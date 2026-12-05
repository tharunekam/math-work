import {createHash} from "node:crypto";
import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {gunzipSync} from "node:zlib";
import {compressCertificate, geometricRows} from "./compress_duals.mjs";

const output = process.argv[2];
if (!output) throw Error("usage: node reproduce_duals.mjs OUTPUT_DIRECTORY");
const prefix = new URL("../erasures/spread21/", import.meta.url);
const receipt = JSON.parse(readFileSync(new URL("receipt.json", prefix)));
const raw = gunzipSync(readFileSync(new URL("physical-trees.jsonl.gz", prefix)));
const digest = createHash("sha256").update(raw).digest("hex");
if (digest !== receipt.trace_sha256) throw Error("original trace digest mismatch");
const words = readFileSync(new URL("source-masks.txt", prefix));
if (createHash("sha256").update(words).digest("hex") !== receipt.words_sha256) {
  throw Error("original catalogue digest mismatch");
}
const masks = words.toString("utf8").trim().split("\n").map(Number);
const records = raw.toString("utf8").trim().split("\n").map(line => JSON.parse(line));
if (records.length !== 1011 || records.some(([mask], index) => mask !== masks[index])) {
  throw Error("original catalogue alignment mismatch");
}
const rows = geometricRows();
const result = records.map(([mask, tree]) => [mask, compressCertificate(rows, mask, tree, 21)]);
const proof = result.map(record => JSON.stringify(record) + "\n").join("");
mkdirSync(output, {recursive: true});
writeFileSync(join(output, "compressed21.jsonl"), proof);
const expected = readFileSync(new URL("compressed21.jsonl", import.meta.url));
if (!expected.equals(Buffer.from(proof))) throw Error("compressed certificate reproduction mismatch");
console.log(JSON.stringify({
  original_trace_sha256: digest,
  compressed_sha256: createHash("sha256").update(proof).digest("hex"),
  profiles: result.length,
  byte_identical: true,
}, null, 2));
