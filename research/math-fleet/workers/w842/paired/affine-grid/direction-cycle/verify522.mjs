import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {capacity, starRequirements} from "./verify464.mjs";
import {homogeneousTwo} from "../refined-246/verify246.mjs";
import {homogeneousMarkersMany} from "./homogeneous-markers-many.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

const triangle = n => n * (n - 1) / 2;
const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");

function tutteCage() {
  // Tutte (3,12)-cage. The 18 chord differences repeat seven times.
  const chords = [17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17];
  const n = 126;
  const adj = Array.from({length: n}, (_, i) => [
    (i + n - 1) % n, (i + 1) % n, (i + n + chords[i % chords.length]) % n,
  ]);
  const edgeId = adj.map(() => new Map());
  let edges = 0;
  for (let u = 0; u < n; u++) {
    assert.equal(new Set(adj[u]).size, 3);
    for (const v of adj[u]) {
      assert.ok(v !== u && adj[v].includes(u));
      assert.notEqual(u % 2, v % 2);
      if (u < v) {
        edgeId[u].set(v, edges);
        edgeId[v].set(u, edges++);
      }
    }
  }
  assert.equal(edges, 189);

  let girth = Infinity;
  for (let start = 0; start < n; start++) {
    const queue = [start];
    const distance = Array(n).fill(-1);
    const parent = Array(n).fill(-1);
    distance[start] = 0;
    for (let i = 0; i < queue.length; i++) {
      const u = queue[i];
      for (const v of adj[u]) {
        if (distance[v] === -1) {
          distance[v] = distance[u] + 1;
          parent[v] = u;
          queue.push(v);
        } else if (parent[u] !== v && parent[v] !== u) {
          girth = Math.min(girth, distance[u] + distance[v] + 1);
        }
      }
    }
    assert.equal(queue.length, n);
  }
  assert.equal(girth, 12);
  return {adj, edgeId, edges, girth};
}


function gadgetColor(a, b) {
  const first = Math.floor(a / 2);
  const second = Math.floor(b / 2);
  if (first === second) return "pairs";
  if (a % 2 === b % 2) return "triangle-" + (a % 2);
  return "between-" + first + "-" + second;
}

function verifyGadget() {
  const losses = Array.from({length: 7}, () => new Set());
  for (let mask = 0; mask < 64; mask++) {
    const vertices = Array.from({length: 6}, (_, i) => i).filter(i => mask & (1 << i));
    const palette = new Set();
    for (let a = 0; a < vertices.length; a++) {
      for (let b = a + 1; b < vertices.length; b++) {
        palette.add(gadgetColor(vertices[a], vertices[b]));
      }
    }
    losses[vertices.length].add(triangle(vertices.length) - palette.size);
  }
  const values = losses.map(row => [...row].sort((a, b) => a - b));
  assert.deepEqual(values, [[0], [0], [0], [0, 2], [0, 2], [4], [9]]);
  return values;
}

// If a vertex set of size r spans r+b edges, these edges support at
// least b+1 independent cycles. Every nonzero binary cycle-space word
// weighs at least 12. In a d-space each used edge appears 2^(d-1) times.
function verifyLocalBounds(losses) {
  assert.ok(7 * 12 > 4 * (18 + 2));
  assert.ok(15 * 12 > 8 * (19 + 3));
  const maxFullStars = [];
  const paletteLower = [];
  for (let j = 0; j <= 6; j++) {
    const available = 34 - j;
    // Nineteen full stars need at least 57-(19+2)=36 incident edges.
    assert.ok(3 * 19 - 21 > available);
    let upper = 18;
    while (upper > 0 && 3 * upper - (upper + 1) > available) upper--;
    maxFullStars.push(upper);
    const largestLoss = Math.max(0, ...losses[j]);
    const minimum = triangle(34) - 2 * upper - largestLoss;
    assert.ok(minimum > 523);
    paletteLower.push(minimum);
  }
  for (const excluded of [521, 523]) {
    for (const row of losses) for (const loss of [0, ...row]) {
      const difference = triangle(33) - excluded - loss;
      assert.ok(difference < 0 || difference % 2 === 1);
    }
  }
  return {maxFullStars, paletteLower};
}

function missingTotals(target, shift, base, cap) {
  const cutoff = shift + triangle(base - 1) - 9;
  const attained = new Uint8Array(cutoff + 1);
  for (let n = 6; n <= base + 3; n++) {
    for (const correction of [0, 9]) {
      for (let full = 0; full <= cap[n - 6]; full++) {
        const total = shift + triangle(n) - correction - 2 * full;
        if (total > 0 && total <= cutoff) attained[total] = 1;
      }
    }
  }
  const missing = [];
  for (let c = target + 1; c <= cutoff; c++) if (!attained[c]) missing.push(c);
  return {cutoff, missing};
}

function verifyFinite(target, shift, base, cap) {
  const {cutoff, missing} = missingTotals(target, shift, base, cap);
  const first = homogeneousTwo(target, missing);
  const [second] = homogeneousMarkersMany([{target, totals: first.remaining}], 1);
  assert.equal(second.remaining.length, 0);
  const rows = [...first.rows, ...second.rows].sort((a, b) => a[1] - b[1]);
  assert.deepEqual(rows.map(row => row[1]), missing);
  let finiteEdges = 0;
  let prefixPalettes = 0;
  let maxAnchors = 0;
  for (const [m, c, a, b, d, mode] of rows) {
    const witness = verifyGraph([m], c, a, b, d, mode);
    finiteEdges += witness.edges;
    prefixPalettes += witness.patterns;
    maxAnchors = Math.max(maxAnchors, witness.order);
  }
  return {
    target, shift, excluded: target - shift, cutoff, required: rows.length,
    largestRequired: missing.at(-1), phases: [first.rows.length, second.rows.length],
    finiteEdges, prefixPalettes, maxAnchors, rowsSha256: digest(rows),
    requiredTotalsSha256: digest(missing), rows,
  };
}

export function verifySixGadget() {
  const host = tutteCage();
  const losses = verifyGadget();
  const local = verifyLocalBounds(losses);
  const base = 116;
  const need = starRequirements(host);
  const cap = capacity(need, 2 * base - 1);
  for (let n = base; n < 2 * base; n++) assert.ok(2 * cap[n - 6] >= n + 8);
  const targets = [[522, 1], [523, 2], [524, 1], [525, 2]];
  const finite = targets.map(([m, h]) => verifyFinite(m, h, base, cap));
  return {
    base, host: {vertices: host.adj.length, edges: host.edges, girth: host.girth},
    losses, local, need, finite,
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifySixGadget(), null, 2));
}
