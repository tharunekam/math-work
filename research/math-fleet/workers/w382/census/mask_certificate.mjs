import {createHash} from "node:crypto";
import {readFileSync, writeFileSync} from "node:fs";
import {maskCapacities, checkMaskCapacities} from "./catalogue_search.mjs";

export function certificateEntries(width, capacities) {
  if (width < 1 || width > 21 || capacities.length !== 2 ** width) {
    throw Error("unsupported masked capacity certificate");
  }
  const bytes = new Uint8Array(2 * capacities.length);
  const progressions = [];
  for (let step = 1; 3 * step < width; step++) {
    for (let start = 0; start + 3 * step < width; start++) {
      const code = 1 + start + width * (step - 1);
      const points = [start, start + step, start + 2 * step, start + 3 * step];
      const mask = points.reduce((word, point) => word | (1 << point), 0);
      progressions.push({code, points, mask});
    }
  }
  let leaves = 0, splits = 0, deletions = 0;
  for (let word = 0; word < capacities.length; word++) {
    const cap = capacities[word];
    let population = 0;
    for (let bits = word; bits !== 0; bits &= bits - 1) population++;
    let reason = 0;
    if (population === cap) {
      leaves++;
    } else {
      const row = progressions.find(row => (word & row.mask) === row.mask);
      if (!row) throw Error("missing local progression");
      for (const point of row.points) {
        const smaller = word ^ (1 << point);
        if (smaller >= word || capacities[smaller] > cap) throw Error("invalid deletion");
        deletions++;
      }
      reason = row.code;
      splits++;
    }
    const entry = cap + 16 * reason;
    if (cap >= 16 || entry >= 4096) throw Error("packed entry overflow");
    bytes[2 * word] = entry & 255;
    bytes[2 * word + 1] = Math.floor(entry / 256);
  }
  return {bytes, leaves, splits, deletions};
}

const [widthText, output] = process.argv.slice(2);
const width = Number(widthText);
if (![10, 12, 16, 20, 21].includes(width) || !output) {
  throw Error("usage: node mask_certificate.mjs WIDTH OUTPUT");
}
const capacities = maskCapacities(width);
checkMaskCapacities(width, capacities);
const {bytes, leaves, splits, deletions} = certificateEntries(width, capacities);
const hash = data => createHash("sha256").update(data).digest("hex");
const expected = JSON.parse(readFileSync(new URL("mask-capacity-tables.json", import.meta.url)));
const reference = expected.tables.find(row => row.width === width);
if (!reference || reference.entries !== capacities.length ||
    reference.capacities_sha256 !== hash(capacities) || reference.certificate_sha256 !== hash(bytes) ||
    reference.leaves !== leaves || reference.splits !== splits || reference.deletions !== deletions) {
  throw Error("local table disagrees with the complete independent receipt");
}
writeFileSync(output, bytes);
console.log(JSON.stringify(reference));
