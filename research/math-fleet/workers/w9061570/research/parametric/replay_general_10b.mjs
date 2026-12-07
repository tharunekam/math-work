import assert from "node:assert/strict";
import fs from "node:fs";
import crypto from "node:crypto";
import { powerfulSeedPrefixes } from "./powerful_seeds.mjs";
import { squareCubePrefixes } from "./square_cube_prefixes.mjs";
import { quadraticOffset } from "./affine_prefix.mjs";
import { normExponentGcd } from "./dense_prefixes.mjs";
import { cubicCover } from "./cubic_covers.mjs";
import { checkTerminalCubeFibers } from "./independent_fibers.mjs";

const report = JSON.parse(fs.readFileSync(new URL("./general-10billion.json", import.meta.url)));
const prefixes = squareCubePrefixes(report.bound);
assert.deepEqual(prefixes, powerfulSeedPrefixes(report.bound));
const csv = prefixes.map(row => row.join(",")).join("\n") + "\n";
const normalized_csv_sha1 = crypto.createHash("sha1").update(csv).digest("hex");
const filtered = { prefix: prefixes.length, offsets: 0, hits: [] };
const census = { normalized_csv_sha1, prefixes: prefixes.length, offsets: 0, nonnegative: 0, squares: [] };
function floorRoot(n) {
  if (n < 2n) return n;
  let x = 10n ** BigInt(Math.ceil(n.toString().length / 2));
  for (;;) {
    const next = (x + n / x) / 2n;
    if (next >= x) return x;
    x = next;
  }
}
for (const [prefix, code] of prefixes) {
  const row = quadraticOffset(prefix, code, hit => filtered.hits.push(hit));
  filtered.offsets += row.offsets;
  const p = BigInt(prefix), c = BigInt(code);
  const cap = 16n * p * p * c * c;
  for (let h = 1n, gap = 0; h < cap; h *= 10n, gap++) {
    census.offsets++;
    const delta = h * (h * (p + 100n) ** 2n - 4n * p * p * c);
    if (delta < 0n) continue;
    census.nonnegative++;
    const y = floorRoot(delta);
    if (y * y === delta) census.squares.push({prefix, code, gap, root: y.toString()});
  }
}
assert.deepEqual(filtered, report.filtered_discriminants);
assert.deepEqual(census, report.prefix_and_unfiltered_discriminants);
const exceptions = prefixes.map(([P,C]) => ({P,C,g:normExponentGcd(C)})).filter(x => x.g !== 1);
assert.deepEqual(exceptions, report.norm_exceptions);
assert.deepEqual(report.noncube_covers.map(x=>[Number(x.P),x.C]), exceptions.map(x=>[x.P,x.C]));
for (const cover of report.noncube_covers) {
  assert.deepEqual(cubicCover(cover.P, cover.C, cover.modulus, cover.prime_bound), cover);
  assert.deepEqual(cover.remaining, []);
}
const witnesses = checkTerminalCubeFibers(report.noncube_covers);
assert.deepEqual(witnesses, report.independent_residue_field_witnesses);
console.log(JSON.stringify({prefixes:prefixes.length, offsets:census.offsets,
  nonnegative:census.nonnegative, squares:census.squares.length, norm_exceptions:exceptions.length,
  noncube_classes:witnesses.length}));
