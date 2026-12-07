// Check bounds, optimal temporal rates, and finite endpoint equality.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const certificates = JSON.parse(readFileSync(new URL("flip-certificates.json", import.meta.url)));

function tick(left, center, right) {
  return left ^ (center | right);
}

function bit(word, i) {
  return (word >>> i) & 1;
}

function flipCount(column, period) {
  let changes = 0;
  for (let t = 0; t < period; t++) {
    changes += bit(column, t) ^ bit(column, (t + 1) % period);
  }
  return changes;
}

function verifyPotential(certificate) {
  const { western_offset: k, potential, factor, endpoint } = certificate;
  const width = k + 2;
  assert.equal(potential.length, 2 ** width);
  assert.equal(Math.min(...potential), 0);
  assert.equal(Math.max(...potential), endpoint);
  let cases = 0;
  for (let row = 0; row < 2 ** width; row++) {
    for (const left of [0, 1]) {
      for (const right of [0, 1]) {
        let next = 0;
        for (let i = 0; i < width; i++) {
          const l = i === 0 ? left : bit(row, i - 1);
          const r = i + 1 === width ? right : bit(row, i + 1);
          next += tick(l, bit(row, i), r) * 2 ** i;
        }
        const westFlip = bit(row, 0) ^ bit(next, 0);
        const centerFlip = bit(row, k) ^ bit(next, k);
        assert.ok(westFlip + potential[row] <= factor * centerFlip + potential[next]);
        cases++;
      }
    }
  }
  return cases;
}

function verifyTorus(certificate) {
  const { western_offset: k, factor, genuine_torus: witness } = certificate;
  const { p: period, spatial, columns_center_east: [first, east] } = witness;
  const columns = [];
  let center = first;
  let right = east;
  for (let j = 0; j < spatial; j++) {
    if (j > 0) assert.ok(center !== first || right !== east);
    columns.push(center);
    let left = 0;
    for (let t = 0; t < period; t++) {
      left |= (bit(center, (t + 1) % period) ^ (bit(center, t) | bit(right, t))) << t;
    }
    [center, right] = [left, center];
  }
  assert.deepEqual([center, right], [first, east]);
  for (let j = 0; j < spatial; j++) {
    for (let t = 0; t < period; t++) {
      const left = bit(columns[(j + 1) % spatial], t);
      const value = bit(columns[j], t);
      const right = bit(columns[(j + spatial - 1) % spatial], t);
      assert.equal(tick(left, value, right), bit(columns[j], (t + 1) % period));
    }
  }
  const numerator = flipCount(columns[k], period);
  const denominator = flipCount(columns[0], period);
  assert.equal(numerator, witness.num);
  assert.equal(denominator, witness.den);
  assert.ok(denominator > 0);
  assert.equal(numerator, factor * denominator);
  return { spatial, period, numerator, denominator };
}

function verifyEndpoint(certificate) {
  const { western_offset: k, factor, endpoint, endpoint_example: ex } = certificate;
  const first = ex.physical_left;
  let row = new Set();
  for (let i = 0; i < ex.width; i++) {
    if (bit(ex.initial, i)) row.add(first + i);
  }
  let w = 0, c = 0;
  for (let t = 0; t < ex.H; t++) {
    const next = new Set();
    for (let z = first - t - 1; z <= first + ex.width + t; z++) {
      if (tick(+row.has(z - 1), +row.has(z), +row.has(z + 1))) next.add(z);
    }
    w += +row.has(-k) ^ +next.has(-k);
    c += +row.has(0) ^ +next.has(0);
    row = next;
  }
  assert.equal(w, ex.w);
  assert.equal(c, ex.c);
  assert.equal(w - factor * c, endpoint);
  return { west_flips: w, center_flips: c };
}

for (const c of certificates) {
  console.log(JSON.stringify({
    west: c.western_offset,
    local_inputs: verifyPotential(c),
    periodic_orbit: verifyTorus(c),
    finite_endpoint: verifyEndpoint(c),
  }));
}
