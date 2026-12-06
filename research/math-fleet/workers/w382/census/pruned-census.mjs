import {createHash} from "node:crypto";
import {readFileSync, writeFileSync} from "node:fs";
import {boundedCensus, maskCapacities, checkMaskCapacities} from "./catalogue_search.mjs";

const [populationText, output, modeText = "2", maskArchive] = process.argv.slice(2);
const population = Number(populationText);
const mode = Number(modeText);
if (![21, 22].includes(population) || !output || ![0, 1, 2, 3, 4].includes(mode)) {
  throw Error("usage: node pruned-census.mjs POPULATION OUTPUT [MODE] [MASKS.u64le]");
}
const capacities = JSON.parse(readFileSync(new URL("maxima-through-45.json", import.meta.url))).caps;
const expected = {
  21: [8281508, "f0b861b586df0e271086aed0f92bb4b5bd34e02949e756e36405c21ae0223087"],
  22: [265779, "cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0"],
};
const hash = createHash("sha256");
const bytes = Buffer.alloc(8);
const catalogue = maskArchive ? Buffer.alloc(8 * expected[population][0]) : null;
let length = 0;
let previous = -1;
const groups = mode >= 3 ? {width: 20, offsets: [0, 5, 10, 15], table: maskCapacities(20)} : null;
if (groups) checkMaskCapacities(groups.width, groups.table);
const result = boundedCensus(45, population, capacities, mode, mask => {
  if (mask <= previous) throw Error("nonincreasing catalogue");
  previous = mask;
  bytes.writeBigUInt64LE(BigInt(mask));
  hash.update(bytes);
  if (catalogue) {
    if (length + bytes.length > catalogue.length) throw Error("catalogue exceeds the specified size");
    bytes.copy(catalogue, length);
    length += bytes.length;
  }
}, groups);
if (groups) {
  result.group_width = groups.width;
  result.offsets = groups.offsets;
  result.mask_table_sha256 = createHash("sha256").update(groups.table).digest("hex");
}
result.binary_sha256 = hash.digest("hex");
if (result.solutions !== expected[population][0] || result.binary_sha256 !== expected[population][1]) {
  throw Error("independent original catalogue digest mismatch");
}
if (catalogue) {
  if (length !== catalogue.length) throw Error("incomplete catalogue bytes");
  writeFileSync(maskArchive, catalogue);
}
result.ordinary_kernel_verified = false;
writeFileSync(output, JSON.stringify(result, null, 2) + "\n");
console.log(JSON.stringify(result));
