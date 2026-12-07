// Recheck the donor templates and every finite chamber obstruction from first principles.
import fs from "node:fs";
import assert from "node:assert/strict";

const fixture = JSON.parse(fs.readFileSync(new URL("band-pair.json", import.meta.url), "utf8"));
const evidence = JSON.parse(fs.readFileSync(new URL("through-two.json", import.meta.url), "utf8"));
const {bands, width, heights, missing} = fixture;
const maskOf = k => 1n << BigInt(k - 1);
const ones = n => (1n << BigInt(n)) - 1n;

function rasterize(tiles, width, height) {
  const grid = Array.from({length: height}, () => new Uint8Array(width));
  const labels = new Set();
  for (const [k, x, y, w, h] of tiles) {
    assert([k, x, y, w, h].every(Number.isSafeInteger));
    assert(k > 0 && k < 255 && !labels.has(k));
    assert(Math.min(w, h) === k && Math.max(w, h) === k + 1);
    assert(x >= 0 && y >= 0 && x + w <= width && y + h <= height);
    labels.add(k);
    for (let row = y; row < y + h; row++) {
      assert(grid[row].slice(x, x + w).every(cell => cell === 0));
      grid[row].fill(k, x, x + w);
    }
  }
  assert(grid.every(row => row.every(Boolean)));
  return grid;
}

const labels = bands.map(board => new Set(board.map(t => t[0])));
const repeated = [...labels[0]].filter(k => labels[1].has(k));
const distinct = [...labels[0], ...labels[1]].filter(k => !repeated.includes(k)).sort((a, b) => a - b);
assert.deepEqual([...repeated].sort((a, b) => a - b), [5, 17, 21, 29, 92]);
assert.equal(distinct.length, 47);
assert.equal(new Set([...distinct, ...repeated, ...missing]).size, 69);
assert.equal([...distinct, ...repeated, ...missing].reduce((s, k) => s + k * (k + 1), 0), 470 ** 2);
const grids = bands.map((board, i) => rasterize(board, width, heights[i]));

function sealedBoxes(unlocked) {
  const boxes = [];
  for (const [band, board] of bands.entries()) {
    const grid = grids[band];
    for (const [k, x, y, w, h] of board) {
      if (!repeated.includes(k) || x === 0 || y === 0 || x + w === width || y + h === heights[band]) continue;
      const ring = [];
      for (let i = x; i < x + w; i++) ring.push(grid[y - 1][i], grid[y + h][i]);
      for (let j = y; j < y + h; j++) ring.push(grid[j][x - 1], grid[j][x + w]);
      if (ring.every(label => !unlocked.has(label))) boxes.push({band, rect: [x, y, w, h]});
    }
  }
  return boxes;
}

function fillingMasks(rect, pool) {
  const [, , w, h] = rect;
  const sums = new Map([[0, new Set([0n])]]);
  for (const k of pool) {
    if (k > Math.min(w, h) || k + 1 > Math.max(w, h)) continue;
    const area = k * (k + 1);
    for (const [used, previous] of [...sums].sort((a, b) => b[0] - a[0])) {
      const total = used + area;
      if (total > w * h) continue;
      if (!sums.has(total)) sums.set(total, new Set());
      for (const subset of previous) sums.get(total).add(subset | maskOf(k));
    }
  }
  return sums.get(w * h) ?? [];
}

function remainingPools(boxes, pool) {
  let choices = new Set([0n]);
  for (const {rect} of boxes) {
    const next = new Set();
    for (const subset of fillingMasks(rect, pool)) {
      for (const used of choices) if (!(used & subset)) next.add(used | subset);
    }
    choices = next;
  }
  return [...choices].map(used => pool.filter(k => !(used & maskOf(k))));
}

function chamber(boardWidth, boardHeight, obstacles, box) {
  const [x, y, w, h] = box;
  assert(w > 0 && h > 0 && x >= 0 && y >= 0 && x + w <= boardWidth && y + h <= boardHeight);
  const fixed = Array(boardHeight).fill(0n);
  for (const [l, t, u, v] of obstacles) {
    const bits = ones(u) << BigInt(l);
    for (let j = t; j < t + v; j++) fixed[j] |= bits;
  }
  const free = Array.from({length: h}, (_, j) => ~(fixed[y + j] >> BigInt(x)) & ones(w));
  for (let j = 0; j < h; j++) {
    while (free[j]) {
      const component = Array(h).fill(0n);
      component[j] = free[j] & -free[j];
      let changed = true;
      while (changed) {
        changed = false;
        for (let i = 0; i < h; i++) {
          let reach = (component[i] | (component[i - 1] ?? 0n) | (component[i + 1] ?? 0n)) & free[i];
          let previous;
          do {
            previous = reach;
            reach = (reach | (reach << 1n) | (reach >> 1n)) & free[i];
          } while (reach !== previous);
          if (reach !== component[i]) changed = true;
          component[i] = reach;
        }
      }
      for (let i = 0; i < h; i++) free[i] &= ~component[i];
      if (!component[0] || !component[h - 1]) continue;
      if (!component.some(v => v & 1n) || !component.some(v => v & (1n << BigInt(w - 1)))) continue;
      const sealed = component.every((row, i) => {
        if (x > 0 && row & 1n && !(fixed[y + i] & (1n << BigInt(x - 1)))) return false;
        if (x + w < boardWidth && row & (1n << BigInt(w - 1)) &&
            !(fixed[y + i] & (1n << BigInt(x + w)))) return false;
        const full = row << BigInt(x);
        if (i === 0 && y > 0 && full & ~fixed[y - 1]) return false;
        if (i === h - 1 && y + h < boardHeight && full & ~fixed[y + h]) return false;
        return true;
      });
      if (sealed) return {rows: component, top: y === 0, bottom: y + h === boardHeight};
    }
  }
  throw Error("Certificate does not identify a whole empty chamber");
}

function checkNoCover(region, pool) {
  assert(!(region.top && region.bottom));
  const rows = region.rows.slice();
  if (region.top) rows.reverse();
  let nodes = 0;
  function search(y, used) {
    nodes++;
    while (y < rows.length && !rows[y]) y++;
    if (y === rows.length) return true;
    const right = rows[y].toString(2).length;
    for (const k of pool) {
      const bit = maskOf(k);
      if (used & bit) continue;
      for (const [w, h] of [[k + 1, k], [k, k + 1]]) {
        const x = right - w;
        if (x < 0 || (!region.top && !region.bottom && y + h > rows.length)) continue;
        const end = Math.min(rows.length, y + h);
        const mask = ones(w) << BigInt(x);
        if (rows.slice(y, end).some(row => (row & mask) !== mask)) continue;
        for (let i = y; i < end; i++) rows[i] ^= mask;
        const success = search(y, used | bit);
        for (let i = y; i < end; i++) rows[i] |= mask;
        if (success) return true;
      }
    }
    return false;
  }
  assert(!search(0, 0n));
  return nodes;
}

const expected = new Set([""]);
for (let i = 0; i < distinct.length; i++) {
  expected.add(String(distinct[i]));
  for (let j = 0; j < i; j++) expected.add([distinct[j], distinct[i]].join());
}
let regions = 0;
let nodes = 0;
for (const entry of evidence) {
  assert(expected.delete(entry.release.join()));
  const unlocked = new Set([...repeated, ...entry.release]);
  const pool = [...unlocked, ...missing].sort((a, b) => a - b);
  const boxes = sealedBoxes(unlocked);
  const choices = remainingPools(boxes, pool);
  assert.equal(choices.length, (entry.cases ?? []).length);
  for (const available of choices) {
    const proof = entry.cases.find(c => c.pool.join() === available.join());
    assert(proof);
    const band = proof.band;
    const obstacles = bands[band].filter(tile => !unlocked.has(tile[0])).map(t => t.slice(1));
    obstacles.push(...boxes.filter(b => b.band === band).map(b => b.rect));
    const region = chamber(width, heights[band], obstacles, proof.box);
    const count = checkNoCover(region, available);
    assert.equal(count, proof.rightNodes);
    nodes += count;
    regions++;
  }
}
assert.equal(expected.size, 0);
process.stdout.write(JSON.stringify({cases: evidence.length, regions, nodes}) + "\n");

export {width, heights, bands, missing, repeated, distinct, sealedBoxes, remainingPools, chamber, checkNoCover};
