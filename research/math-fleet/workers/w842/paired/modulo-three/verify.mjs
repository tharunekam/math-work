import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {homogeneousTwo} from "../affine-grid/refined-246/verify246.mjs";
import {homogeneousMarkersMany} from "../affine-grid/direction-cycle/homogeneous-markers-many.mjs";
import {verifyGraph} from "../bounded-nine-model.mjs";

const triangle = n => n * (n - 1) / 2;
const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");
const lastSmall = 126;
const oddWidth = n => Math.floor(n / 4) - (Math.floor(n / 4) % 2 === 0 ? 1 : 0);

function leastAtLeast(k) {
  let n = Math.ceil((1 + Math.sqrt(1 + 8 * k)) / 2);
  while (triangle(n - 1) >= k) n--;
  while (triangle(n) < k) n++;
  return n;
}

function leastMatchingOrder(k) {
  let n = leastAtLeast(k);
  while ((triangle(n) - k) % 3 !== 0) n++;
  return n;
}

function blockParameters(k) {
  assert.ok(k >= 124 && k % 3 !== 2);
  const first = leastMatchingOrder(k);
  for (let n = first; n <= Math.max(20, first); n++) {
    if ((triangle(n) - k) % 3) continue;
    const used = (triangle(n) - k) / 3;
    const width = oddWidth(n);
    if (used <= width * width) return {n, width, used};
  }
  throw new Error("no block construction");
}

function allBlocks(width) {
  const blocks = [];
  for (let a = 0; a < width; a++) for (let b = 0; b < width; b++) {
    blocks.push([a, width + b, 2 * width + (a + b) % width, 3 * width + (a + 2 * b) % width]);
  }
  return blocks;
}

function prescribedLarge(m, c) {
  assert.ok(Number.isSafeInteger(c) && c <= 2 ** 48);
  assert.ok(Number.isSafeInteger(m) && m >= 3 && c > m && c >= 127 && (c - m) % 3 !== 0);
  const h = m % 3 + 1;
  const lower = leastAtLeast(m - 2);
  if (h === 3 && triangle(lower) === m - 2) {
    const n = leastAtLeast(c - 1);
    const used = triangle(n) - (c - 1);
    assert.ok(n >= 7 && used <= n - 2);
    return {type: "cyclic windows", h: 1, n, used};
  }
  const k = c - h;
  assert.equal((m - h + 3) % 3, 2);
  assert.notEqual(k % 3, 2);
  return {type: "transversal blocks", h, ...blockParameters(k)};
}

function auditWidths() {
  const missing = [];
  for (let k = 0; k < 172; k++) {
    if (k % 3 === 2) continue;
    let found = false;
    for (let n = 0; n <= 24; n++) {
      const width = Math.max(0, oddWidth(n));
      const loss = triangle(n) - k;
      if (loss >= 0 && loss % 3 === 0 && loss / 3 <= width * width) found = true;
    }
    if (!found) missing.push(k);
  }
  assert.equal(missing.at(-1), 123);
  for (let n = 20; n <= 35; n++) assert.ok(oddWidth(n) ** 2 >= n - 2);
  for (let k = 124; k <= 20000; k++) if (k % 3 !== 2) {
    const {n, width, used} = blockParameters(k);
    assert.ok(used >= 0 && used <= width * width && width % 2 === 1);
    assert.equal(triangle(n) - 3 * used, k);
  }
  return missing;
}

function auditLiteralBlocks() {
  let checkedSets = 0;
  for (const width of [1, 3, 5, 7, 9, 11, 15, 21]) {
    const blocks = allBlocks(width);
    const usedPairs = new Set();
    for (const block of blocks) {
      assert.equal(new Set(block).size, 4);
      for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) {
        const key = block[i] + "," + block[j];
        assert.ok(!usedPairs.has(key));
        usedPairs.add(key);
      }
    }
    if (width > 3) continue;
    const n = 4 * width;
    for (const retained of [0, 1, blocks.length]) {
      const colors = Array.from({length: n}, (_, a) =>
        Array.from({length: n}, (_, b) => Math.min(a,b) * n + Math.max(a,b)));
      for (let i = 0; i < retained; i++) {
        const [a,b,c,d] = blocks[i];
        for (const [[u,v],[w,x]] of [[[a,b],[c,d]], [[a,c],[b,d]], [[a,d],[b,c]]]) {
          colors[w][x] = colors[x][w] = colors[u][v];
        }
      }
      for (let mask = 0; mask < 2 ** n; mask++) {
        checkedSets++;
        const selected = Array.from({length: n}, (_, i) => i).filter(i => mask & (1 << i));
        const palette = new Set();
        for (let i = 0; i < selected.length; i++) for (let j = i + 1; j < selected.length; j++) {
          palette.add(colors[selected[i]][selected[j]]);
        }
        const complete = blocks.slice(0, retained).filter(block => block.every(v => mask & (1 << v))).length;
        assert.equal(palette.size, triangle(selected.length) - 3 * complete);
        if (selected.every(v => v < 2 * width) || selected.every(v => v >= 2 * width)) {
          assert.equal(complete, 0);
        }
      }
    }
  }
  return checkedSets;
}

function auditWindows() {
  let checkedSets = 0;
  for (let n = 7; n <= 12; n++) {
    const pairs = new Set();
    for (let i = 0; i < n; i++) {
      for (const [u, v] of [[i, (i+3)%n], [(i+1)%n, (i+2)%n]]) {
        const key = Math.min(u,v) * n + Math.max(u,v);
        assert.ok(!pairs.has(key));
        pairs.add(key);
      }
    }
    for (let mask = 0; mask < 2 ** n - 1; mask++) {
      checkedSets++;
      const selected = Array.from({length: n}, (_, i) => Boolean(mask & (1 << i)));
      const s = selected.filter(Boolean).length;
      const complete = selected.filter((_, i) =>
        [0,1,2,3].every(d => selected[(i+d)%n])).length;
      assert.ok(complete <= Math.max(0, s - 3));
    }
  }
  return checkedSets;
}

function smallColorings() {
  let remaining = [];
  const rows = [];
  for (let m = 3; m < lastSmall; m++) {
    const totals = [];
    for (let c = m + 1; c <= lastSmall; c++) if ((c-m)%3 !== 0) totals.push(c);
    const first = homogeneousTwo(m, totals, 64);
    rows.push(...first.rows);
    if (first.remaining.length) remaining.push({target: m, totals: first.remaining});
  }
  for (const d of [1,2]) {
    const next = homogeneousMarkersMany(remaining, d, 64);
    for (const state of next) rows.push(...state.rows);
    remaining = next.filter(state => state.remaining.length)
      .map(state => ({target: state.target, totals: state.remaining}));
  }
  assert.equal(remaining.length, 0);
  rows.sort((a,b) => a[0] - b[0] || a[1] - b[1]);
  let index = 0;
  let edges = 0;
  let prefixPalettes = 0;
  let maxAnchors = 0;
  const phases = [0,0,0];
  for (let m = 3; m < lastSmall; m++) for (let c = m+1; c <= lastSmall; c++) {
    if ((c-m)%3 === 0) continue;
    const [target,total,a,b,d,code] = rows[index++];
    assert.equal(m, target);
    assert.equal(c, total);
    const literal = verifyGraph([m], c, a, b, d, code);
    phases[d]++;
    edges += literal.edges;
    prefixPalettes += literal.patterns;
    maxAnchors = Math.max(maxAnchors,literal.order);
  }
  assert.equal(index, rows.length);
  return {required: rows.length, phases, edges, prefixPalettes, maxAnchors, rowsSha256: digest(rows)};
}

export {prescribedLarge};

export function verifyDifferingResidues() {
  const missing = auditWidths();
  const blockSubsets = auditLiteralBlocks();
  const windowSubsets = auditWindows();
  for (let c = 127; c <= 700; c++) for (let m = 3; m < c; m++) {
    if ((c-m)%3 === 0) continue;
    const shape = prescribedLarge(m,c);
    if (shape.type === "cyclic windows") assert.equal(1+triangle(shape.n)-shape.used,c);
    else assert.equal(shape.h+triangle(shape.n)-3*shape.used,c);
  }
  return {missing, blockSubsets, windowSubsets, small: smallColorings()};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyDifferingResidues(),null,2));
}
