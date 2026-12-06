import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {fieldCoordinates, verifyGeometry463} from "./geometry463.mjs";
import {homogeneousMarkersMany} from "./homogeneous-markers-many.mjs";
import {homogeneousTwo} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

const target = 463;
const triangle = n => n * (n - 1) / 2;
const digest = rows => createHash("sha256").update(JSON.stringify(rows)).digest("hex");

function primitiveCapacity(order) {
  let best = {type: "empty", order, cells: 0};
  for (const prime of [7, 11]) {
    const layerLimit = (prime + 1) / 2;
    for (let labels = 1; labels <= prime * prime; labels++) {
      const extra = order - 2 * labels;
      if (extra < 0) break;
      for (let full = 0; full <= layerLimit && 2 * prime * full <= extra; full++) {
        const partial = full < layerLimit ?
          Math.min(extra - 2 * prime * full, 2 * prime - 1) : 0;
        const extraCells = Math.min(labels, Math.floor(partial * partial / 4));
        const cells = labels * full + extraCells;
        if (cells > best.cells) {
          best = {type: "field", order, cells, prime, labels, full, partial};
        }
      }
    }
  }

  // A single rational rectangular layer is also a matching component.
  for (let left = 1; 2 * left * left + 2 * left <= order; left++) {
    const right = Math.floor((order - left) / (2 * left + 1));
    if (right < left) continue;
    const cells = left * right;
    if (cells > best.cells) {
      best = {type: "rational", order, cells, left, right};
    }
  }
  return best;
}


function auditPrimitive(component, fields) {
  if (component.type === "empty") {
    assert.equal(component.cells, 0);
    return {cells: 0, edges: 0, anchors: 0};
  }

  let selected;
  let positions;
  let layerSizes;
  if (component.type === "field") {
    const {prime, labels, full, partial} = component;
    positions = fields.get(prime);
    const left = Math.floor(partial / 2);
    const right = partial - left;
    const inside = [];
    const outside = [];
    for (let label = 0; label < prime * prime; label++) {
      if (partial > 0 &&
          positions[full][label][0] < left &&
          positions[full][label][1] < right) {
        inside.push(label);
      } else {
        outside.push(label);
      }
    }
    selected = inside.slice(0, labels);
    selected.push(...outside.slice(0, labels - selected.length));
    assert.equal(selected.length, labels);
    assert.equal(new Set(selected).size, labels);
    layerSizes = Array.from({length: full}, () => [prime, prime]);
    if (partial > 0) layerSizes.push([left, right]);
  } else {
    const {left, right} = component;
    selected = Array.from({length: left * right}, (_, index) => index);
    positions = [selected.map(index => [index % left, Math.floor(index / left)])];
    layerSizes = [[left, right]];
  }

  const usedEdges = new Set();
  let anchors = 2 * selected.length;
  let cells = 0;
  for (let layer = 0; layer < layerSizes.length; layer++) {
    const [left, right] = layerSizes[layer];
    for (let index = 0; index < selected.length; index++) {
      const [x, y] = positions[layer][selected[index]];
      if (x >= left || y >= right) continue;
      const a0 = 2 * index;
      const a1 = a0 + 1;
      const b = anchors + x;
      const c = anchors + left + y;
      for (const [u, v] of [[a0, b], [a1, c], [a0, c], [a1, b]]) {
        assert.notEqual(u, v);
        const key = Math.min(u, v) + "," + Math.max(u, v);
        assert.ok(!usedEdges.has(key));
        usedEdges.add(key);
      }
      cells++;
    }
    anchors += left + right;
  }
  assert.equal(cells, component.cells);
  assert.equal(usedEdges.size, 4 * cells);
  assert.ok(anchors <= component.order);
  return {cells, edges: usedEdges.size, anchors};
}

function auditCapacity(model) {
  const fields = new Map([7, 11].map(prime => [prime, fieldCoordinates(prime)]));
  const descriptors = new Map();
  for (const component of model.single) {
    const {order, cells, ...geometry} = component;
    const key = JSON.stringify(geometry);
    if (!descriptors.has(key)) descriptors.set(key, component);
  }
  let cells = 0;
  let edges = 0;
  let largestPrimitive = 0;
  for (const component of descriptors.values()) {
    const replay = auditPrimitive(component, fields);
    cells += replay.cells;
    edges += replay.edges;
    largestPrimitive = Math.max(largestPrimitive, replay.anchors);
  }
  for (let order = 0; order < model.capacity.length; order++) {
    const entry = model.capacity[order];
    assert.equal(entry.parts.reduce((sum, part) => sum + part, 0), order);
    assert.equal(
      entry.parts.reduce((sum, part) => sum + model.single[part].cells, 0),
      entry.cells
    );
    assert.ok(entry.parts.length <= 2);
  }
  return {primitiveGeometries: descriptors.size, cells, edges, largestPrimitive};
}


function capacityModel463() {
  const base = 254;
  const cutoff = 1 + triangle(base - 1);
  const single = Array.from({length: 2 * base}, (_, n) => primitiveCapacity(n));
  const capacity = single.map((component, n) => {
    let best = {cells: component.cells, parts: [n]};
    for (let a = 1; 2 * a <= n; a++) {
      const cells = single[a].cells + single[n - a].cells;
      if (cells > best.cells) best = {cells, parts: [a, n - a]};
    }
    return best;
  });
  assert.equal(capacity[base - 1].cells, 378);
  const minExcess = Math.min(...capacity.slice(base).map((row, i) => 2 * row.cells - 3 * (base + i)));
  assert.equal(minExcess, 3);
  const attained = new Uint8Array(cutoff + 1);
  for (let n = 0; n <= base + 2; n++) {
    for (let e = 0; e <= capacity[n].cells; e++) {
      const colors = 1 + triangle(n + 1) - 2 * e;
      if (colors > 0 && colors <= cutoff) attained[colors] = 1;
    }
  }
  const missing = [];
  for (let c = target + 1; c <= cutoff; c++) if (!attained[c]) missing.push(c);
  assert.equal(missing.length, 4865);
  assert.equal(missing.at(-1), 30881);
  return {base, cutoff, minExcess, single, capacity, missing};
}

function unpack(packed) {
  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  assert.equal(packed.length % 6, 0);
  const rows = [];
  for (let start = 0; start < packed.length; start += 6) {
    let bits = 0;
    for (let i = 5; i >= 0; i--) {
      const digit = alphabet.indexOf(packed[start + i]);
      assert.ok(digit >= 0);
      bits = 64 * bits + digit;
    }
    const code = bits % 32768;
    bits = Math.floor(bits / 32768);
    const d = bits % 8;
    bits = Math.floor(bits / 8);
    const b = bits % 512;
    const a = Math.floor(bits / 512);
    const roles = [triangle(a), a, triangle(b), b, triangle(d), d, a * b, a * d, b * d];
    let mode = code;
    let total = 1;
    for (const count of roles) {
      if (mode % 3 === 2) total += count;
      if (mode % 3 === 1 && count > 0) total++;
      mode = Math.floor(mode / 3);
    }
    rows.push([target, total, a, b, d, code]);
  }
  return rows;
}

function rediscover(missing) {
  const first = homogeneousTwo(target, missing);
  const rows = first.rows.slice();
  let remaining = first.remaining;
  for (const size of [1, 2]) {
    const [next] = homogeneousMarkersMany([{target, totals: remaining}], size);
    rows.push(...next.rows);
    remaining = next.remaining;
  }
  assert.equal(remaining.length, 0);
  return rows.sort((a, b) => a[1] - b[1]);
}

export function verify463(packed, regenerate = false) {
  const model = capacityModel463();
  const components = auditCapacity(model);
  const rows = unpack(packed);
  assert.deepEqual(rows.map(row => row[1]), model.missing);
  if (regenerate) assert.deepEqual(rediscover(model.missing), rows);
  let finiteEdges = 0;
  let prefixPalettes = 0;
  let maxAnchors = 0;
  const phases = [0, 0, 0];
  for (const [m, c, a, b, d, code] of rows) {
    const result = verifyGraph([m], c, a, b, d, code);
    finiteEdges += result.edges;
    prefixPalettes += result.patterns;
    maxAnchors = Math.max(maxAnchors, result.order);
    phases[d]++;
  }
  const rowsSha256 = digest(rows);
  assert.equal(rowsSha256, "b3b461956ac0b92af109d39f1fdcfcc840a22e923bddd20252043d8ebacfe81b");
  return {
    target, components, base: model.base, cutoff: model.cutoff,
    minExcess: model.minExcess, maxFiniteMissing: model.missing.at(-1),
    required: rows.length, phases, finiteEdges, prefixPalettes, maxAnchors, rowsSha256,
    requiredTotalsSha256: digest(model.missing),
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const packed = readFileSync(new URL("./463-rows.packed", import.meta.url), "utf8");
  const finite = verify463(packed, process.argv.includes("--rediscover"));
  const geometry = verifyGeometry463();
  console.log(JSON.stringify({finite, geometry}, null, 2));
}
