// Reproduce the geometric-rule closure and emit the exact low mask stream
// consumed by indexed_catalogue_cover.cpp. Extra arguments are hexadecimal
// square masks for which an explicit replacement chain should be printed.
import {readFileSync, writeFileSync, readdirSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {gunzipSync} from "node:zlib";
import {createHash} from "node:crypto";
import {rootData} from "./raw_order11_refinements.mjs";
import {loadRecipes, validateRectangle} from "./raw_rectangle_recipes.mjs";
import {closeInventoryMasks, encodeDeltas} from "./close_raw_rectangle_rules.mjs";

const [zip, lowOutput, highOutput, ...targets] = process.argv.slice(2);
if (!zip || !lowOutput || !highOutput) throw Error("usage: node join_raw_archive.mjs joined-catalogue.zip low.delta high.delta [mask...]");
const hash = bytes => createHash("sha256").update(bytes).digest("hex");
const source = readFileSync(zip);
if (hash(source) !== "3fadb5c8b60e39ebf5cd564655c89a7390e1e447dd071c72002be2462b334418") throw Error("historical archive hash");
const data = gunzipSync(execFileSync("unzip", ["-p", zip, "combined.delta.gz"], {maxBuffer: 32 * 1024 * 1024}));
if (hash(data) !== "56f118abc1cc8f24ca15841701de12d1ef31e2f8cbccacd85d79fe5063a4f6cc") throw Error("historical stream hash");
const initial = [];
let last = 0n, value = 0n, shift = 0n;
for (const byte of data) {
  value |= BigInt(byte & 127) << shift;
  if (byte & 128) { shift += 7n; continue; }
  if (!value) throw Error("zero delta");
  last += value; initial.push(last); value = shift = 0n;
}
if (shift || initial.length !== 1047721) throw Error("invalid historical stream");

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
for (const mask of read("./raw-order11-low-supplement-masks.json")) initial.push(BigInt("0x" + mask));
for (const board of rootData()) initial.push(BigInt("0x" + board.mask));

const {byParent} = loadRecipes();
const recipes = [...byParent].flatMap(([k, set]) => [...set.keys()].map(hex => [k, hex]));
const censusFiles = readdirSync(new URL(".", import.meta.url)).filter(name =>
  /^raw-rectangular-donors-order(?:[2-9]|10-\d+)\.json$/.test(name)).sort();
for (const name of censusFiles) {
  const file = read("./" + name);
  for (const [k, hex, tiles] of file.placements ?? file) {
    validateRectangle(k, k + 1, BigInt("0x" + hex), tiles);
    recipes.push([k, hex]);
  }
}
const result = closeInventoryMasks(initial, recipes, targets.length > 0);
const low = [], high = [];
for (const m of result.known) (m >> 126n ? high : low).push(m);
for (const [out, masks] of [[lowOutput, low], [highOutput, high]]) {
  const bytes = encodeDeltas(masks);
  writeFileSync(out, bytes);
  console.log(JSON.stringify({out, count:masks.length, bytes:bytes.length, sha256:hash(bytes)}));
}
console.log(JSON.stringify({initial:result.initial, positive:result.known.size, rounds:result.rounds}));
if (targets.length) {
  const ids = new Map(result.added.map((m, i) => [m, i]));
  for (const hex of targets) {
    let current = BigInt("0x" + hex);
    if (!result.known.has(current)) throw Error("requested square absent");
    const steps = [];
    while (ids.has(current)) {
      const i = ids.get(current), old = result.parents[i], child = result.recipeMasks[i];
      const dropped = old & ~current;
      if (!dropped || dropped & (dropped - 1n)) throw Error("invalid derivation");
      steps.unshift({parentSquare:old.toString(16), label:dropped.toString(2).length,
        childRectangle:child.toString(16), result:current.toString(16)});
      current = old;
    }
    console.log(JSON.stringify({requested:hex, seed:current.toString(16), steps}));
  }
}
