import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {higherCapacity, auditHigherCapacity} from "./higher-capacity.mjs";
import {homogeneousMany} from "./homogeneous-many.mjs";
import {matchingBound} from "./matching34.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";
import {witnesses, verifyOrderedTemplate} from "../../ordered-endpoints/ordered-endpoints.mjs";

const ranges = [
  [36, 22, 575, 585], [38, 24, 644, 653], [40, 27, 717, 726], [42, 28, 790, 805],
  [44, 30, 873, 886], [46, 33, 956, 969], [48, 35, 1039, 1058], [50, 37, 1134, 1151],
];
const triangle = n => n * (n - 1) / 2;
const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");

function verifyRange(range, model, markers, ordered) {
  const [order, maximum, first, last] = range;
  const bounds = Array.from({length: order / 2 + 1}, (_, t) => matchingBound(order, t));
  assert.equal(Math.max(...bounds), maximum);
  const jobs = [];
  for (let target = first; target <= last; target++) {
    const shift = (target - 1) % 2 === triangle(order) % 2 ? 1 : 2;
    const excluded = target - shift;
    assert.equal(excluded % 2, triangle(order) % 2);
    assert.ok(triangle(order - 2) < excluded && excluded < triangle(order) - 2 * maximum);
    const totals = model.missing.filter(k => k > excluded).map(k => k + shift);
    jobs.push({target, shift, excluded, totals});
  }

  const generated = homogeneousMany(jobs, 0, 512);
  const templates = new Map();
  const targetReports = [];
  let orderedEdges = 0;
  let orderedAttachments = 0;
  let orderedPalettes = 0;
  let maxAnchors = 0;
  for (let i = 0; i < jobs.length; i++) {
    const {target, totals, shift, excluded} = jobs[i];
    assert.equal(generated[i].target, target);
    const required = new Set(totals);
    const markerRows = markers.get(target);
    assert.ok(Array.isArray(markerRows));
    const rows = [...generated[i].rows, ...markerRows.map(row => [target, ...row])];
    rows.sort((left, right) => left[1] - right[1]);
    for (const row of rows) {
      const [m, total, a, b, d, code] = row;
      assert.equal(m, target);
      assert.ok(row.every(Number.isSafeInteger));
      assert.ok(a >= 0 && b >= 0 && d >= 0 && code >= 0 && code < 3 ** 9);
      assert.ok(required.delete(total));
      const description = [total, a, b, d, code];
      const key = description.join(",");
      let group = templates.get(key);
      if (!group) {
        group = {description, targets: []};
        templates.set(key, group);
      }
      group.targets.push(target);
    }
    const orderedRows = ordered.filter(row => row.m === target);
    for (const row of orderedRows) {
      assert.ok(required.delete(row.c));
      const verified = verifyOrderedTemplate(row);
      orderedEdges += verified.finiteEdges;
      orderedAttachments += verified.attachments;
      orderedPalettes += verified.prefixPalettes;
      maxAnchors = Math.max(maxAnchors, verified.anchors);
    }
    assert.equal(required.size, 0);
    targetReports.push({
      target, shift, excludedInternal: excluded, required: totals.length,
      twoClass: generated[i].rows.length, markerTemplates: markerRows.length,
      orderedTemplates: orderedRows.length, requiredSha256: digest(totals),
      rowsSha256: digest(rows), orderedRowsSha256: digest(orderedRows),
    });
  }

  let finiteEdges = orderedEdges;
  let attachments = orderedAttachments;
  let prefixPalettes = orderedPalettes;
  for (const {description, targets} of templates.values()) {
    const [total, a, b, d, code] = description;
    const checked = verifyGraph(targets, total, a, b, d, code);
    finiteEdges += checked.edges;
    attachments += checked.order;
    prefixPalettes += checked.patterns;
    maxAnchors = Math.max(maxAnchors, checked.order);
  }
  assert.equal(templates.size > 0, true);
  return {
    order, maximum, bounds, targetReports,
    requiredPairs: targetReports.reduce((sum, row) => sum + row.required, 0),
    twoClass: generated.reduce((sum, job) => sum + job.rows.length, 0),
    markerTemplates: targetReports.reduce((sum, row) => sum + row.markerTemplates, 0),
    orderedTemplates: targetReports.reduce((sum, row) => sum + row.orderedTemplates, 0),
    homogeneousTemplatesChecked: templates.size,
    finiteEdges, attachments, prefixPalettes, maxAnchors,
    witnessDigest: digest(targetReports.map(row => [row.target, row.rowsSha256, row.orderedRowsSha256])),
  };
}

export function verifyHigher(markerCertificates, onProgress = () => {}) {
  const model = higherCapacity();
  const capacity = auditHigherCapacity(model);
  const markers = new Map(markerCertificates.map(entry => [entry.target, entry.rows]));
  assert.equal(markers.size, markerCertificates.length);
  const ordered = witnesses.filter(row => [652, 653, 873].includes(row.m));
  assert.equal(ordered.length, 6);
  const groups = ranges.map(range => {
    const group = verifyRange(range, model, markers, ordered);
    onProgress(group);
    return group;
  });
  const sum = key => groups.reduce((count, group) => count + group[key], 0);
  const targets = groups.flatMap(group => group.targetReports.map(row => row.target));
  assert.equal(targets.length, 113);
  assert.equal(markers.size, targets.length);
  assert.equal(sum("requiredPairs"), 352546);
  assert.equal(sum("twoClass"), 346711);
  assert.equal(sum("markerTemplates"), 5829);
  assert.equal(sum("orderedTemplates"), 6);
  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE",
    nativeNode: "pending", nativeLean: "pending", targets, capacity, groups,
    capacitySha256: digest(model.capacity.map(row => row.cells)),
    missingSha256: digest(model.missing), requiredPairs: sum("requiredPairs"),
    twoClass: sum("twoClass"), markerTemplates: sum("markerTemplates"),
    orderedTemplates: sum("orderedTemplates"),
    homogeneousTemplatesChecked: sum("homogeneousTemplatesChecked"),
    finiteEdges: sum("finiteEdges"), attachments: sum("attachments"),
    prefixPalettes: sum("prefixPalettes"),
    maxAnchors: Math.max(...groups.map(group => group.maxAnchors)),
    witnessDigest: digest(groups.map(group => group.witnessDigest)),
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
  const result = verifyHigher(read("higher-marker-certificates.json"), group => {
    console.error(JSON.stringify({order: group.order, requiredPairs: group.requiredPairs}));
  });
  assert.deepEqual(result, read("matching36-50-report.json").result);
  console.log(JSON.stringify(result, null, 2));
}
