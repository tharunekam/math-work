import {readFileSync} from "node:fs";
import {gunzipSync} from "node:zlib";
import {createHash} from "node:crypto";
import {allLifts} from "./signed_squared_square_lifts.mjs";

const read = path => readFileSync(new URL(path, import.meta.url), "utf8");
const data = path => JSON.parse(read(path));

export function knownSquareInventories() {
  const cap = 126;
  const byMask = new Set();
  const add = hex => byMask.add(hex);
  const finite = data("../r121/finite-square-inventory-masks.json");
  const gzip = Buffer.from(finite.gzip_base64, "base64");
  if (createHash("sha256").update(gzip).digest("hex") !== finite.compressed_sha256)
    throw new Error("finite atlas SHA-256 mismatch");
  let mask = 0n, delta = 0n, shift = 0n;
  for (const byte of gunzipSync(gzip)) {
    delta |= BigInt(byte & 127) << shift;
    if (byte & 128) {
      shift += 7n;
      continue;
    }
    mask += delta;
    add(mask.toString(16));
    delta = 0n;
    shift = 0n;
  }
  if (shift !== 0n || byMask.size !== finite.mask_count)
    throw new Error("incomplete finite atlas");
  
  const perfect = read("./perfect-square-seeds-21-24.jsonl").trim().split(/\r?\n/).map(JSON.parse);
  const imperfect = data("./imperfect-squared-layouts-13-20.json").seeds.map(({side,squares}) =>
    [side, squares.map(([s,x,y]) => [s,x,y,s,s])]);
  for (const [side, cells] of [...perfect, ...imperfect]) {
    for (const hex of allLifts(side, cells, cap).out?.keys() ?? []) add(hex);
  }
  for (const hex of Object.keys(data("./rectangular-donor-prefix-covers.json").recipes)) add(hex);
  if (byMask.size !== 93132) throw new Error("baseline reconstruction mismatch");
  return byMask;
}
