import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {capacityModel, auditCapacity} from "./matching347.mjs";
import {checkTop} from "./collision-packing.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";
import {verifyOrderedTemplate} from "../../ordered-endpoints/ordered-endpoints.mjs";

const target = 656;
const ordered = {"m":656,"c":12941,"a":105,"b":118,"d":1,"aa":3,"bb":3,"dd":0,"at":2,"bt":2,"dt":0,"ab":2,"ad":2,"bd":4};
const digest = rows => createHash("sha256").update(JSON.stringify(rows)).digest("hex");

export function verify656(rows) {
  const geometry = checkTop(38);
  assert.equal(geometry.original, 24);
  assert.equal(geometry.tested.length, 21);
  assert.equal(geometry.surviving.length, 1);
  assert.equal(geometry.surviving[0].t, 10);
  assert.deepEqual(geometry.surviving[0].profile, [[8,6], [8,6], [8,6]]);
  // Two of these supports would have at least six of their ten labels in common.
  // The independent grid-intersection proof covers every pair of matched layers.
  const model = capacityModel();
  const components = auditCapacity(model);
  assert.equal(model.cutoff, 31626);
  const totals = model.missing.filter(n => n > target - 1).map(n => n + 1);
  const required = new Set(totals);
  const extra = verifyOrderedTemplate(ordered);
  assert.ok(required.delete(ordered.c));
  const phases = Array(7).fill(0);
  let edges = extra.finiteEdges, attachments = extra.attachments;
  let palettes = extra.prefixPalettes, maxAnchors = extra.anchors;
  for (const [m, c, a, b, d, code] of rows) {
    assert.ok(m === target && required.delete(c));
    assert.ok(d >= 0 && d < phases.length);
    const checked = verifyGraph([m], c, a, b, d, code);
    edges += checked.edges;
    attachments += checked.order;
    palettes += checked.patterns;
    maxAnchors = Math.max(maxAnchors, checked.order);
    phases[d]++;
  }
  assert.equal(required.size, 0);
  assert.deepEqual(phases, [4230,77,36,4,3,1,1]);
  assert.equal(digest(rows), "eb8e79501532391246c66022f5233dfd58302582096ff0b44a52857025199852");
  return {target, required: totals.length, phases, ordered: {input: ordered, report: extra},
    edges, attachments, palettes, maxAnchors, rowsSha256: digest(rows),
    requiredTotalsSha256: digest(totals), combinedSha256: digest([rows, ordered]), components};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const rows = JSON.parse(readFileSync(new URL("./656-rows.json", import.meta.url), "utf8"));
  console.log(JSON.stringify(verify656(rows), null, 2));
}
