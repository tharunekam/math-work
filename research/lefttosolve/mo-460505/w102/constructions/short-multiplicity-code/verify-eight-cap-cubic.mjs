// Cubic secants of ternary eight-caps in projective three-space.
// Usage: node verify-eight-cap-cubic.mjs

function vectorId(v) {
  return v.reduceRight((id, x) => 3 * id + x, 0);
}

const points = [];
const pointIndex = new Map();
for (let id = 1; id < 81; id++) {
  let rest = id;
  const v = [];
  for (let j = 0; j < 4; j++) {
    v.push(rest % 3);
    rest = Math.floor(rest / 3);
  }
  if (v.find(x => x !== 0) !== 1) continue;
  pointIndex.set(vectorId(v), points.length);
  pointIndex.set(vectorId(v.map(x => (3 - x) % 3)), points.length);
  points.push(v);
}
const lines = Array.from({ length: 40 }, () => []);
for (let i = 0; i < 40; i++) {
  for (let j = 0; j < i; j++) {
    const middle = [1, 2].map(t =>
      pointIndex.get(vectorId(points[i].map((a, k) => (a + t * points[j][k]) % 3))));
    lines[i][j] = lines[j][i] = middle;
  }
}

const pairs = [];
for (let i = 0; i < 8; i++)
  for (let j = i + 1; j < 8; j++) pairs.push([i, j]);

// Process one labelled vertex at a time. Once processed, its degree is three.
const cubicGraphs = [];
const degree = Array(8).fill(0);
const chosen = [];
function cubicAt(vertex) {
  if (vertex === 8) {
    cubicGraphs.push(chosen.slice());
    return;
  }
  const next = pairs.flatMap(([a, b], edge) => a === vertex && degree[b] < 3 ? [edge] : []);
  function completeVertex(start, remaining) {
    if (remaining === 0) {
      cubicAt(vertex + 1);
      return;
    }
    for (let j = start; j <= next.length - remaining; j++) {
      const edge = next[j];
      const end = pairs[edge][1];
      chosen.push(edge);
      degree[end]++;
      completeVertex(j + 1, remaining - 1);
      degree[end]--;
      chosen.pop();
    }
  }
  completeVertex(0, 3 - degree[vertex]);
}
cubicAt(0);

const basis = points.flatMap((v, i) => v.reduce((sum, x) => sum + x, 0) === 1 ? [i] : []);
const optional = points.flatMap((_, i) => basis.includes(i) ? [] : [i]);
let caps = 0;
let admissible = 0;
function test(cap) {
  caps++;
  const low = [];
  const high = [];
  for (const [i, j] of pairs) {
    const interior = lines[cap[i]][cap[j]];
    low.push(interior.reduce((m, p) => p < 32 ? m | (1 << p) : m, 0));
    high.push(interior.reduce((m, p) => p >= 32 ? m | (1 << (p - 32)) : m, 0));
  }
  for (const graph of cubicGraphs) {
    let lo = 0, hi = 0, ok = true;
    for (const edge of graph) {
      if ((lo & low[edge]) || (hi & high[edge])) {
        ok = false;
        break;
      }
      lo |= low[edge];
      hi |= high[edge];
    }
    if (ok) admissible++;
  }
}
function extend(cap, start) {
  if (cap.length === 8) {
    test(cap);
    return;
  }
  const blocked = new Set(cap);
  for (let i = 0; i < cap.length; i++)
    for (let j = 0; j < i; j++)
      for (const p of lines[cap[i]][cap[j]]) blocked.add(p);
  for (let i = start; i < optional.length; i++)
    if (!blocked.has(optional[i])) extend([...cap, optional[i]], i + 1);
}
extend(basis, 0);
if (points.length !== 40 || caps !== 890 || cubicGraphs.length !== 19355 || admissible !== 0)
  throw Error("Cubic eight-cap census disagrees with the exact receipt");
console.log(JSON.stringify({ normalized_eight_caps: caps, labelled_cubic_graphs: cubicGraphs.length,
  cap_graph_pairs: caps * cubicGraphs.length, disjoint_secant_cubic_configurations: admissible }));
