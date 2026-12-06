import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {higherCapacity, auditHigherCapacity} from "./higher-capacity.mjs";
import {matchingBound} from "./matching34.mjs";
import {checkTop} from "./collision-packing.mjs";
import {homogeneousMany} from "./homogeneous-many.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";
import {verifyOrderedTemplate} from "../../ordered-endpoints/ordered-endpoints.mjs";
const triangle = n => n * (n - 1) / 2;
const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");

function verifyRange(range, model, markers, ordered) {
  const {order, first, last} = range;
  const bounds = Array.from({length: order / 2 + 1}, (_, t) => matchingBound(order, t));
  let maximum = Math.max(...bounds);
  if (order <= 50) {
    const top = checkTop(order);
    assert.equal(top.original, maximum);
    assert.equal(top.surviving.length, 0);
    maximum--;
  }
  const jobs = [];
  for (let target = first; target <= last; target++) {
    const shift = (target - 1) % 2 === triangle(order) % 2 ? 1 : 2;
    const excluded = target - shift;
    assert.equal(excluded % 2, triangle(order) % 2);
    assert.ok(triangle(order - 2) < excluded && excluded < triangle(order) - 2 * maximum);
    const exceptional = model.missing.filter(k => k > excluded).map(k => k + shift);
    const totals = exceptional.filter(c => c % 3 === target % 3);
    jobs.push({target, shift, excluded, exceptional: exceptional.length, totals});
  }

  const generated = homogeneousMany(jobs, 0, 512);
  const templates = new Map();
  const targetReports = [];
  let orderedEdges = 0;
  let orderedAttachments = 0;
  let orderedPalettes = 0;
  let maxAnchors = 0;
  for (let i = 0; i < jobs.length; i++) {
    const {target, totals, shift, excluded, exceptional} = jobs[i];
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
      target, shift, excludedInternal: excluded, exceptional,
      coveredByResidueTheorem: exceptional - totals.length, required: totals.length,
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
    exceptional: targetReports.reduce((sum, row) => sum + row.exceptional, 0),
    coveredByResidueTheorem: targetReports.reduce((sum, row) => sum + row.coveredByResidueTheorem, 0),
    requiredPairs: targetReports.reduce((sum, row) => sum + row.required, 0),
    twoClass: generated.reduce((sum, job) => sum + job.rows.length, 0),
    markerTemplates: targetReports.reduce((sum, row) => sum + row.markerTemplates, 0),
    orderedTemplates: targetReports.reduce((sum, row) => sum + row.orderedTemplates, 0),
    homogeneousTemplatesChecked: templates.size,
    finiteEdges, attachments, prefixPalettes, maxAnchors,
    witnessDigest: digest(targetReports.map(row => [row.target, row.rowsSha256, row.orderedRowsSha256])),
  };
}

export function verifyRanges(packet, onProgress = () => {}) {
  const model = higherCapacity();
  const capacity = auditHigherCapacity(model);
  const markers = new Map(packet.markers.map(entry => [entry.target, entry.rows]));
  const ordered = packet.ordered;
  const targets = new Set();
  for (const {order, first, last} of packet.ranges) {
    assert.ok(Number.isInteger(order) && order >= 40 && order <= 72 && order % 2 === 0);
    assert.ok(Number.isSafeInteger(first) && Number.isSafeInteger(last) && first <= last);
    for (let target = first; target <= last; target++) {
      assert.ok(!targets.has(target));
      targets.add(target);
    }
  }
  assert.equal(markers.size, packet.markers.length);
  assert.deepEqual([...targets].sort((a,b)=>a-b), [...markers.keys()].sort((a,b)=>a-b));
  assert.ok(ordered.every(row => targets.has(row.m)));
  const groups = packet.ranges.map(range => {
    const group = verifyRange(range, model, markers, ordered);
    onProgress(group);
    return group;
  });
  const total = key => groups.reduce((sum, group) => sum + group[key], 0);
  return {targets: [...targets].sort((a,b)=>a-b), capacity, groups,
    cofiniteExceptions: total("exceptional"), coveredByResidueTheorem: total("coveredByResidueTheorem"),
    requiredLiteral: total("requiredPairs"), twoClass: total("twoClass"),
    markerTemplates: total("markerTemplates"), orderedTemplates: total("orderedTemplates"),
    homogeneousTemplatesChecked: total("homogeneousTemplatesChecked"),
    finiteEdges: total("finiteEdges"), attachments: total("attachments"),
    prefixPalettes: total("prefixPalettes"), maxAnchors: Math.max(...groups.map(g => g.maxAnchors)),
    witnessDigest: digest(groups.map(group => group.witnessDigest))};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const read = path => JSON.parse(readFileSync(path, "utf8"));
  if (process.argv.length !== 4) throw Error("Usage: node verify-ranges.mjs certificates.json report.json");
  const actual = verifyRanges(read(process.argv[2]), group => console.error("Verified order", group.order));
  assert.deepEqual(actual, read(process.argv[3]));
  console.log(JSON.stringify(actual, null, 2));
}
