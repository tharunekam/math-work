import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {matchingBound, criticalPatterns} from "./matching34.mjs";
import {runMatching32Audit} from "./matching32.mjs";
import {capacityModel} from "./matching347.mjs";
import {homogeneousTwo} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

const triangle = n => n * (n - 1) / 2;
const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");

// The coordinate maps are identical to those used in matching347.mjs.
function fieldCoordinates(prime) {
  const mod = value => ((value % prime) + prime) % prime;
  const points = Array.from(
    {length: prime * prime},
    (_, index) => [index % prime, Math.floor(index / prime)]
  );
  const directions = Array.from({length: prime}, (_, slope) => [1, slope]);
  directions.push([0, 1]);
  const layers = [];
  const used = new Set();

  for (let first = 0; first <= prime; first += 2) {
    const second = first + 1;
    assert.ok(!used.has(first) && !used.has(second));
    used.add(first);
    used.add(second);
    const [a, b] = directions[first];
    const [c, d] = directions[second];
    const determinant = mod(a * d - b * c);
    let inverse = 1;
    while (inverse < prime && mod(inverse * determinant) !== 1) inverse++;
    assert.ok(inverse < prime);
    const positions = points.map(([x, y]) => [
      mod(inverse * (d * x - c * y)),
      mod(inverse * (a * y - b * x))
    ]);
    assert.equal(new Set(positions.map(point => point.join(","))).size, prime * prime);
    layers.push(positions);
  }
  return layers;
}

// Test all normalized seven-label configurations required by the hand proof.
function auditSeven(prime, layers) {
  const pop = new Uint8Array(1 << prime);
  for (let i = 1; i < pop.length; i++) pop[i] = pop[i >> 1] + (i & 1);
  const cardinality = new Uint8Array(128);
  for (let mask = 1; mask < 128; mask++) cardinality[mask] = cardinality[mask >> 1] + (mask & 1);
  const pointAt = layers.map(positions => {
    const inverse = Array(prime * prime);
    positions.forEach(([x,y], label) => { inverse[x * prime + y] = label; });
    return inverse;
  });
  const seen = new Set();
  let generated = 0;
  let largest = 0;
  let witness = null;

  function inspect(labels) {
    generated++;
    labels.sort((a,b) => a-b);
    const key = labels.join(",");
    if (seen.has(key)) return false;
    seen.add(key);
    const types = [];
    for (const layer of layers) {
      const costs = Array(8).fill(99);
      const chosen = Array(8).fill(0);
      const rows = new Uint16Array(128);
      const cols = new Uint16Array(128);
      costs[0] = 0;
      for (let mask = 1; mask < 128; mask++) {
        const bit = mask & -mask;
        const i = 31 - Math.clz32(bit);
        const tail = mask ^ bit;
        const [x,y] = layer[labels[i]];
        rows[mask] = rows[tail] | (1 << x);
        cols[mask] = cols[tail] | (1 << y);
        const endpoints = pop[rows[mask]] + pop[cols[mask]];
        const cells = cardinality[mask];
        if (endpoints < costs[cells]) {
          costs[cells] = endpoints;
          chosen[cells] = mask;
        }
      }
      types.push({costs, chosen});
    }
    const dp = [Array(17).fill(99)];
    const from = [];
    dp[0][0] = 0;
    for (let l = 0; l < layers.length; l++) {
      const next = Array(17).fill(99);
      const previous = Array(17).fill(null);
      for (let old = 0; old <= 16; old++) {
        if (dp[l][old] > 15) continue;
        for (let count = 0; count <= 7; count++) {
          const total = Math.min(16, old + count);
          const cost = dp[l][old] + types[l].costs[count];
          if (cost < next[total]) {
            next[total] = cost;
            previous[total] = [old,count];
          }
        }
      }
      dp.push(next);
      from.push(previous);
    }
    const last = dp.at(-1);
    for (let e = 0; e <= 16; e++) if (last[e] <= 15) largest = Math.max(largest,e);
    if (last[16] > 15) return false;
    let count = 16;
    const selected = [];
    for (let l = layers.length - 1; l >= 0; l--) {
      const [old,e] = from[l][count];
      const mask = types[l].chosen[e];
      const used = labels.filter((label,i) => mask & (1 << i));
      selected.unshift({layer:l,labels:used,coordinates:used.map(label=>layers[l][label]),cost:types[l].costs[e]});
      count = old;
    }
    witness = {prime,labels,selected,endpoints:last[16]};
    return true;
  }

  sweep: for (let l = 0; l < layers.length; l++) {
    const at = (x,y) => pointAt[l][x * prime + y];
    for (let u = 1; u < prime; u++) {
      for (let v = u + 1; v < prime; v++) {
        for (const transpose of [false,true]) {
          const grid = [];
          for (const x of [0,1]) for (const y of [0,u,v]) {
            grid.push(transpose ? at(y,x) : at(x,y));
          }
          for (let extra = 0; extra < prime * prime; extra++) {
            if (!grid.includes(extra) && inspect([...grid,extra])) break sweep;
          }
        }
        for (let a = 2; a < prime; a++) {
          const grid = [];
          for (const x of [0,1,a]) for (const y of [0,u,v]) grid.push(at(x,y));
          for (let first = 0; first < 9; first++) {
            for (let second = first + 1; second < 9; second++) {
              if (inspect(grid.filter((_,i) => i !== first && i !== second))) break sweep;
            }
          }
        }
      }
    }
  }
  return {prime,generated,unique:seen.size,largest,witness};
}

export function auditPrivate404() {
  const bounds = Array.from({length: 15}, (_, t) => matchingBound(29, t));
  assert.deepEqual(bounds, [0,13,13,13,13,14,16,16,16,15,11,11,6,2,0]);
  const critical = [];
  for (let t = 0; t <= 14; t++) {
    for (const footprint of criticalPatterns(29, t, 16)) {
      critical.push({labels: t, profile: footprint.map(x => [x.cells, x.endpoints, x.collisions])});
    }
  }
  assert.equal(critical.length, 12);
  const seven = critical.filter(x => x.labels === 7);
  assert.equal(seven.length, 6);
  for (const {profile} of seven) {
    const cost = profile.reduce((sum, entry) => sum + entry[2], 0);
    assert.ok(cost >= 19);
    assert.ok(profile.some(([e,h]) => e === 6 && h === 5 || e === 7 && h === 6));
    if (!profile.some(([e,h]) => e === 6 && h === 5)) {
      assert.ok(cost + 2 > triangle(7));
    }
  }
  const eight = critical.filter(x => x.labels === 8);
  assert.deepEqual(eight.map(x => x.profile), [
    [[8,6,14],[8,6,14]], [[8,6,14],[8,7,11]],
  ]);
  const projections = runMatching32Audit().projections;
  assert.ok(projections.every(row => row.minimumProjection >= 5));
  const fields = [5,7,11].map(prime => auditSeven(prime, fieldCoordinates(prime)));
  assert.deepEqual(fields.map(row => [row.generated,row.unique,row.largest]), [
    [2628,2385,15], [15960,14760,15], [149580,140832,15],
  ]);
  assert.ok(fields.every(row => row.witness === null));
  return {bounds, critical, projections, fields, maximumFullCells: 15};
}

export function verify404(markerRows) {
  const audit = auditPrivate404();
  const model = capacityModel();
  assert.equal(model.capacity[253].cells, 378);
  assert.ok(2 * model.capacity[253].cells >= 3 * 253 - 3);
  for (let n = 254; n <= 507; n++) assert.ok(2 * model.capacity[n].cells >= 3 * n);

  const cutoff = 1 + triangle(253);
  const attained = new Uint8Array(cutoff + 1);
  for (let n = 0; n <= 256; n++) {
    for (let cells = 0; cells <= model.capacity[n].cells; cells++) {
      const c = 1 + triangle(n + 1) - 2 * cells;
      if (c >= 0 && c <= cutoff) attained[c] = 1;
    }
  }
  const totals = [];
  for (let c = 405; c <= cutoff; c++) if (!attained[c]) totals.push(c);
  assert.equal(totals.length, 4665);
  assert.equal(totals.at(-1), 30881);
  assert.equal(digest(totals), "d9990213593889557bd9d7e612e3e8115e7e8e5b8e8e3b69fa5bcaaa4352a95c");
  const two = homogeneousTwo(404, totals, 512);
  assert.equal(two.rows.length, 4273);
  const remaining = new Set(two.remaining);
  for (const row of markerRows) {
    assert.equal(row[0], 404);
    assert.ok(remaining.delete(row[1]));
  }
  assert.equal(remaining.size, 0);
  const rows = [...two.rows, ...markerRows].sort((a,b) => a[1] - b[1]);
  const required = new Set(totals);
  const phases = [0,0,0,0];
  let edges = 0;
  let prefixPalettes = 0;
  let maxAnchors = 0;
  for (const [target,total,a,b,d,code] of rows) {
    assert.equal(target, 404);
    assert.ok(required.delete(total));
    assert.ok([a,b,d,code].every(Number.isSafeInteger));
    assert.ok(a >= 0 && b >= 0 && d >= 0 && d <= 3);
    const checked = verifyGraph([404], total, a, b, d, code);
    phases[d]++;
    edges += checked.edges;
    prefixPalettes += checked.patterns;
    maxAnchors = Math.max(maxAnchors, checked.order);
  }
  assert.equal(required.size, 0);
  assert.deepEqual(phases, [4273,364,25,3]);
  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE", nativeNode: "pending", nativeLean: "pending",
    target: 404, audit, cutoff, requiredPairs: rows.length, phases, edges, prefixPalettes, maxAnchors,
    totalsSha256: digest(totals), rowsSha256: digest(rows), markerSha256: digest(markerRows),
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
  const result = verify404(read("private404-markers.json"));
  assert.deepEqual(result, read("private404-report.json").result);
  console.log(JSON.stringify(result, null, 2));
}
