import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";
import {verifyGraph} from "../../bounded-nine-model.mjs";

// T(n) = binomial(n,2). The constructor accepts the two allowed tail conventions.
const triangle = n => n * (n - 1) / 2;
const smallRows = [[8,13,1,5,0,750],[8,26,5,5,0,1458],[9,14,3,5,0,20],[9,27,5,5,0,1459],[13,26,3,7,0,25],[14,27,3,7,0,52],[19,26,3,7,0,23],[20,27,3,7,0,50]];

function leastOrder(c, background) {
  let n = 1;
  while (background + triangle(n) < c) n++;
  return n;
}

function describe(k, background, c) {
  assert.ok(Number.isSafeInteger(k) && k >= 5);
  assert.ok(background === 1 || background === 2);
  const target = triangle(k) + background - 3;
  assert.ok(Number.isSafeInteger(c) && c > target);
  const n = leastOrder(c, background);
  const d = background + triangle(n) - c;
  assert.ok(n >= k && d >= 0 && d <= n - 2);
  if (d % 2 === 0) return {order: n, shape: "path", centers: d / 2, correction: false};
  if (d >= 5) return {order: n, shape: "path", centers: (d - 5) / 2, correction: true};
  if (n % 2) {
    return {order: n + 1, shape: d === 1 ? "cycle" : "tetrahedron",
      centers: (n + d) / 2, correction: false};
  }
  const centers = (n + d - 5) / 2;
  if (d === 3 && centers < 4) {
    const row = smallRows.find(r => r[0] === target && r[1] === c);
    assert.ok(row);
    return {row};
  }
  return {order: n + 1, shape: d === 1 ? "path" : "diamond", centers, correction: true};
}

// The degree-three star is centered at an original vertex. Every missing
// incidence gets its own new leaf. The edges of this completed graph are anchors.
function starBundle(shape, v) {
  const edges = [];
  if (shape === "path" || shape === "cycle") {
    for (let i = 1; i < v; i++) edges.push([i - 1, i]);
    if (shape === "cycle") { assert.ok(v >= 3); edges.push([0, v - 1]); }
  } else {
    assert.ok(v >= 4);
    for (let i = 0; i < 4; i++)
      for (let j = i + 1; j < 4; j++)
        if (!(shape === "diamond" && i === 2 && j === 3)) edges.push([i, j]);
    // Subdivide edge 0--1, including for the minimum, unsubdivided case.
    const chain = [0, ...Array.from({length: v - 4}, (_, i) => i + 4), 1];
    edges.splice(edges.findIndex(([a, b]) => a === 0 && b === 1), 1);
    for (let i = 1; i < chain.length; i++) edges.push([chain[i - 1], chain[i]]);
  }
  const stars = Array.from({length: v}, () => []);
  for (const [id, [a, b]] of edges.entries()) {
    assert.notEqual(a, b);
    stars[a].push(id);
    stars[b].push(id);
  }
  const innerEdges = edges.length;
  let leaf = v;
  for (let i = 0; i < v; i++) {
    assert.ok(stars[i].length <= 3);
    while (stars[i].length < 3) {
      stars[i].push(edges.length);
      edges.push([i, leaf++]);
    }
  }
  assert.equal(edges.length, 3 * v - innerEdges);
  return {stars, edgeAnchors: edges.length, innerEdges};
}

function paint(spec, background) {
  const {order, shape, centers, correction} = spec;
  const {stars, edgeAnchors} = starBundle(shape, centers);
  assert.ok(edgeAnchors + (correction ? 4 : 0) <= order);
  const pair = (a, b) => triangle(Math.max(a, b)) + Math.min(a, b);
  const colors = Array.from({length: triangle(order)}, (_, i) => background + i);
  let next = background + colors.length;
  const painted = new Set();
  function monochrome(vertices) {
    for (let i = 0; i < vertices.length; i++) for (let j = 0; j < i; j++) {
      const id = pair(vertices[i], vertices[j]);
      assert.ok(!painted.has(id));
      painted.add(id);
      colors[id] = next;
    }
    next++;
  }
  for (const star of stars) monochrome(star);
  const gadget = correction ? Array.from({length: 4}, (_, i) => edgeAnchors + i) : [];
  if (gadget.length) monochrome(gadget);
  return {order, colors, pair, stars, gadget, background};
}

// Read every induced palette from edge colors. Maintain per-color incidences
// as successive Gray-code masks add or remove one anchor.
function literalSubsets(graph) {
  const {order, colors, pair, background} = graph;
  assert.ok(order <= 22);
  const counts = new Int32Array(Math.max(...colors, 1) + 1);
  const seen = new Set([1]);
  let previous = 0, distinct = 0;
  for (let step = 1; step < 2 ** order; step++) {
    const mask = step ^ (step >>> 1);
    const changed = previous ^ mask;
    const v = 31 - Math.clz32(changed);
    const up = (changed & mask) !== 0;
    let others = mask & ~changed;
    while (others) {
      const bit = others & -others;
      const w = 31 - Math.clz32(bit);
      const id = colors[pair(v, w)];
      if (up) { if (counts[id]++ === 0) distinct++; }
      else { if (--counts[id] === 0) distinct--; }
      others ^= bit;
    }
    seen.add(background + distinct);
    previous = mask;
  }
  return seen;
}

export function verifyTriangularMinus() {
  const small = smallRows.map(([m, c, a, b, d, code]) => {
    const {edges, patterns} = verifyGraph([m], c, a, b, d, code);
    return {m, c, edges, palettes: patterns};
  });
  let cases = 0, exceptional = 0;
  const shapes = {};
  for (let k = 5; k <= 90; k++) for (const h of [1, 2]) {
    const m = triangle(k) + h - 3;
    for (let c = m + 1; c <= h + triangle(k + 9); c++) {
      const spec = describe(k, h, c);
      cases++;
      if (spec.row) { exceptional++; continue; }
      const {order, centers: e, correction, shape} = spec;
      const size = shape === "path" ? (e ? 2 * e + 1 : 0) :
        shape === "cycle" ? 2 * e : shape === "tetrahedron" ? 2 * e - 2 : 2 * e - 1;
      assert.ok(size + (correction ? 4 : 0) <= order);
      assert.equal(h + triangle(order) - 2 * e - (correction ? 5 : 0), c);
      shapes[shape] = (shapes[shape] ?? 0) + 1;
    }
  }
  // Reuse literal graphs independent of target k, then test every designated
  // smaller member of that tail convention's family that is in the range.
  let distinctGraphs = 0, subsets = 0, avoidedPairs = 0;
  const cache = new Map();
  for (const h of [1, 2]) for (let k = 5; k <= 15; k++) {
    const m = triangle(k) + h - 3;
    for (let c = m + 1; c <= h + triangle(15); c++) {
      const spec = describe(k, h, c);
      if (spec.row) continue;
      const key = JSON.stringify([h, c, spec]);
      if (!cache.has(key)) {
        const graph = paint(spec, h);
        assert.equal(h + new Set(graph.colors).size, c);
        cache.set(key, literalSubsets(graph));
        distinctGraphs++;
        subsets += 2 ** spec.order;
      }
      const spectrum = cache.get(key);
      assert.ok(spectrum.has(c) && !spectrum.has(m));
      avoidedPairs++;
    }
  }
  return {arithmeticCases: cases, exceptional, shapes, distinctGraphs,
    literalAnchorSubsets: subsets, avoidedPairs, small};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyTriangularMinus(), null, 2));
}
