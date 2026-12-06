import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";

const triangle = n => n * (n - 1) / 2;

function gadgetColor(a, b, delta) {
  if (delta === 9) {
    // Six points from the affine plane F3²: two complete parallel rows.
    const dx = (b % 3 - a % 3 + 3) % 3;
    const dy = Math.floor(b / 3) - Math.floor(a / 3);
    return dx === 0 ? "vertical" : "slope-" + ((dy * dx) % 3);
  }
  const first = Math.floor(a / 2);
  const second = Math.floor(b / 2);
  if (first === second) return "pairs";
  if (a % 2 !== b % 2) return "between-" + first + "-" + second;
  if (a % 2 === 0 || delta === 7) return "triangle-" + (a % 2);
  return "edge-" + a + "-" + b;
}

function gadgetLosses(delta) {
  const rows = Array.from({length: 7}, () => new Set());
  for (let mask = 0; mask < 64; mask++) {
    const vertices = Array.from({length: 6}, (_, i) => i).filter(i => mask & (1 << i));
    const colors = new Set();
    for (let i = 0; i < vertices.length; i++) {
      for (let j = i + 1; j < vertices.length; j++) {
        colors.add(gadgetColor(vertices[i], vertices[j], delta));
      }
    }
    rows[vertices.length].add(triangle(vertices.length) - colors.size);
  }
  const losses = rows.map(row => [...row].sort((a, b) => a - b));
  assert.ok(losses.slice(0, 6).every((row, j) => row.every(d => d % 2 === 0 && d - j <= 1)));
  assert.deepEqual(losses[6], [delta + 2]);
  return losses;
}

// colors = h + T(n) - deficit. Only the exact deficit delta, with no
// smaller-star correction, calls for a second anchor order.
export function chooseConstruction(k, delta, h, colors) {
  assert.ok(Number.isSafeInteger(k) && k >= 33);
  assert.ok([5, 7, 9].includes(delta));
  assert.ok(h === 1 || h === 2);
  assert.ok(Number.isSafeInteger(colors));
  const exactTriangle = value => BigInt(value) * BigInt(value - 1) / 2n;
  const internal = BigInt(colors) - BigInt(h);
  assert.ok(internal > exactTriangle(k) - BigInt(delta));
  let n = Math.ceil((1 + Math.sqrt(1 + 8 * Number(internal))) / 2);
  while (exactTriangle(n - 1) >= internal) n--;
  while (exactTriangle(n) < internal) n++;
  const d = Number(exactTriangle(n) - internal);
  assert.ok(n >= k && d >= 0 && d <= n - 2);
  const shape = {k, delta, h, colors, order: n, deficit: d, centers: 0,
    cycles: 0, gadget: false, repeats: 0, type: ""};
  if (d % 2 === 0) {
    return {...shape, type: "path", centers: d / 2};
  }
  if (d < delta) {
    return {...shape, type: "small", repeats: d};
  }
  if (d > delta) {
    return {...shape, type: "corrected path", gadget: true, centers: (d - delta - 2) / 2};
  }
  assert.ok(n > k);
  if (n % 2 === 1) {
    return {...shape, type: "cycle chain", order: n + 1, centers: (n + delta) / 2, cycles: delta};
  }
  return {...shape, type: "corrected cycle chain", order: n + 1,
    centers: (n - 2) / 2, cycles: 4, gadget: true};
}

// Produce the actual monochrome stars as lists of three anchor indices.
// A graph edge inside the center graph becomes one shared anchor of two
// stars. Every missing degree is filled with its own new pendant-edge anchor.
// For nine independent cycles use a subdivided prism, whose every vertex
// lies on a cycle. Omitting any vertex therefore lowers its cycle rank.
function buildStars(centers, cycleCount) {
  const stars = Array.from({length: centers}, () => []);
  const cycles = [];
  let anchors = 0;
  function join(a, b) {
    assert.ok(a !== b && stars[a].length < 3 && stars[b].length < 3);
    stars[a].push(anchors);
    stars[b].push(anchors++);
  }
  if (cycleCount === 0) {
    for (let i = 1; i < centers; i++) join(i - 1, i);
  } else if (cycleCount === 9) {
    const rim = cycleCount - 1;
    assert.ok(centers >= 2 * rim);
    for (let i = 0; i < rim; i++) {
      const next = (i + 1) % rim;
      if (i !== 0) join(i, next);
      join(rim + i, rim + next);
      join(i, rim + i);
    }
    const subdivided = [0, ...Array.from({length: centers - 2 * rim}, (_, i) => 2 * rim + i), 1];
    for (let i = 1; i < subdivided.length; i++) join(subdivided[i - 1], subdivided[i]);
    cycles.push([...subdivided, ...Array.from({length: rim - 2}, (_, i) => 2 + i)]);
    cycles.push(Array.from({length: rim}, (_, i) => rim + i));
  } else {
    assert.ok(centers >= 3 * cycleCount);
    let start = 0;
    for (let i = 0; i < cycleCount; i++) {
      const length = Math.floor(centers / cycleCount) + (i < centers % cycleCount ? 1 : 0);
      const cycle = Array.from({length}, (_, j) => start + j);
      cycles.push(cycle);
      for (let j = 0; j < length; j++) join(cycle[j], cycle[(j + 1) % length]);
      if (i > 0) join(cycles[i - 1][1], cycle[0]);
      start += length;
    }
  }
  if (cycleCount > 0) {
    const centerEdges = anchors;
    assert.equal(centerEdges - centers + 1, cycleCount);
    const covered = new Set();
    for (const cycle of cycles) {
      assert.equal(cycle.length, new Set(cycle).size);
      for (let i = 0; i < cycle.length; i++) {
        const a = cycle[i], b = cycle[(i + 1) % cycle.length];
        assert.ok(stars[a].some(edge => stars[b].includes(edge)));
        covered.add(a);
      }
    }
    assert.equal(covered.size, centers);
  }
  for (const star of stars) while (star.length < 3) star.push(anchors++);
  const expected = centers === 0 ? 0 : 2 * centers + 1 - cycleCount;
  assert.equal(anchors, expected);
  return {stars, anchors, cycles};
}

// A color modification is a list of otherwise distinct anchor pairs that
// all receive one common fresh color. All unlisted pairs keep private colors.
export function finiteColoring(shape) {
  const {stars, anchors, cycles} = buildStars(shape.centers, shape.cycles);
  const groups = stars.map(([a, b, c]) => [[a, b], [a, c], [b, c]]);
  let next = anchors;
  if (shape.gadget) {
    const same = new Map();
    for (let i = 0; i < 6; i++) for (let j = i + 1; j < 6; j++) {
      const color = gadgetColor(i, j, shape.delta);
      if (!same.has(color)) same.set(color, []);
      same.get(color).push([next + i, next + j]);
    }
    for (const block of same.values()) if (block.length > 1) groups.push(block);
    next += 6;
  }
  for (let i = 0; i < shape.repeats; i++) {
    groups.push([[next, next + 1], [next + 2, next + 3]]);
    next += 4;
  }
  assert.ok(next <= shape.order);
  const used = new Set();
  let loss = 0;
  for (const group of groups) {
    loss += group.length - 1;
    for (const [a, b] of group) {
      assert.ok(a !== b && a >= 0 && b >= 0 && a < shape.order && b < shape.order);
      const key = Math.min(a, b) + "," + Math.max(a, b);
      assert.ok(!used.has(key));
      used.add(key);
    }
  }
  const n = BigInt(shape.order);
  assert.equal(BigInt(shape.h) + n * (n - 1n) / 2n - BigInt(loss), BigInt(shape.colors));
  return {order: shape.order, h: shape.h, groups, stars, cycles, usedAnchors: next};
}

// For an arbitrary nonempty subset of r center vertices inducing q full
// cycles, at least 2r+1-q incident graph edges are required. If q is the
// entire positive cycle count, all centers have been selected. The row
// sweep checks the resulting upper envelope without enumerating subsets.
function checkCritical(shape, graph, losses) {
  const gap = triangle(shape.k) - shape.delta;
  assert.ok(triangle(shape.k - 1) < gap);
  if (shape.repeats > 0) {
    assert.ok(shape.repeats < shape.delta);
    return;
  }
  const rows = shape.gadget ? losses : [[0]];
  for (let j = 0; j < rows.length; j++) {
    for (const d of rows[j]) {
      assert.ok(d % 2 === 0 || d > shape.delta);
      const s = shape.k + 1;
      if (s > shape.order) continue;
      for (let r = 0; r <= shape.centers; r++) {
        const maxCycles = r === shape.centers ? shape.cycles : Math.max(0, shape.cycles - 1);
        const lower = r === 0 ? 0 : Math.max(0, 2 * r + 1 - maxCycles);
        if (lower + j > s) continue;
        if (r === shape.centers && j === (shape.gadget ? 6 : 0) && graph.usedAnchors > s) continue;
        assert.ok(triangle(s) - 2 * r - d > gap);
      }
    }
  }
}

export function verifyUniform() {
  const losses = {5: gadgetLosses(5), 7: gadgetLosses(7), 9: gadgetLosses(9)};
  const types = {};
  const digest = createHash("sha256");
  let examples = 0;
  for (const k of [33, 34, 35, 36, 39, 64, 95, 96]) {
    for (const delta of [5, 7, 9]) for (const h of [1, 2]) {
      for (const n of [k, k + 1, k + 2, 2 * k]) {
        for (let d = 0; d <= n - 2; d++) {
          const colors = h + triangle(n) - d;
          if (colors <= h + triangle(k) - delta) continue;
          const shape = chooseConstruction(k, delta, h, colors);
          const graph = finiteColoring(shape);
          checkCritical(shape, graph, losses[delta]);
          types[shape.type] = (types[shape.type] || 0) + 1;
          const sampleHash = createHash("sha256").update(JSON.stringify([shape, graph.groups])).digest("hex");
          digest.update(sampleHash + "\n");
          examples++;
        }
      }
    }
  }
  return {scope: "all k >= 33, delta in {5,7,9}, h in {1,2}, c > h + T(k) - delta",
    losses, samples: examples, types, coloredGroupsSha256: digest.digest("hex")};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyUniform(), null, 2));
}
