"use strict";

function cube(n) {
  const N = 2 ** n;
  const edges = [];
  const incidence = Array.from({length: N}, () => []);
  function parity(x) {
    let bit = 0;
    while (x) { x &= x - 1; bit ^= 1; }
    return bit;
  }
  for (let i = 0; i < n; i++) {
    for (let x = 0; x < N; x++) {
      if (x & (1 << i)) continue;
      const y = x ^ (1 << i), index = edges.length;
      edges.push({x, y, i, negative: parity(x & ((1 << i) - 1))});
      incidence[x].push(index);
      incidence[y].push(index);
    }
  }
  return {n, N, edges, incidence};
}

function other(e, x) { return e.x ^ e.y ^ x; }

function shortestNegative(g, active) {
  let best = [];
  for (let root = 0; root < g.N; root++) {
    const start = 2 * root, target = start + 1;
    const parent = Array(2 * g.N).fill(-1), via = Array(2 * g.N).fill(-1);
    const queue = [start];
    parent[start] = start;
    for (let q = 0; q < queue.length && parent[target] < 0; q++) {
      const state = queue[q], x = state >> 1;
      for (const index of g.incidence[x]) {
        if (!active.has(index)) continue;
        const e = g.edges[index], next = 2 * other(e, x) + ((state & 1) ^ e.negative);
        if (parent[next] >= 0) continue;
        parent[next] = state; via[next] = index; queue.push(next);
      }
    }
    if (parent[target] < 0) continue;
    const path = [];
    for (let cur = target; cur !== start; cur = parent[cur]) path.push(via[cur]);
    if (!best.length || path.length < best.length) best = path.reverse();
  }
  if (best.length) {
    const used = new Set(best);
    if (used.size !== best.length || !best.reduce((p, i) => p ^ g.edges[i].negative, 0))
      throw Error("not a simple negative cycle");
  }
  return best;
}

function switchingLoss(g, active) {
  let loss = active.size;
  for (let signs = 0; signs < 2 ** (g.N - 1); signs++) {
    let count = 0;
    for (const i of active) {
      const e = g.edges[i];
      count += ((signs >> e.x) ^ (signs >> e.y) ^ e.negative) & 1;
    }
    loss = Math.min(count, loss);
  }
  return loss;
}

function kernelVectors(g, active) {
  const size = 2 * g.N;
  const rows = [];
  for (let start = 0; start < size; start++) {
    const distance = Array(size).fill(-1), queue = [start];
    distance[start] = 0;
    for (let q = 0; q < queue.length; q++) {
      const s = queue[q], x = s >> 1;
      for (const i of g.incidence[x]) {
        if (!active.has(i)) continue;
        const e = g.edges[i], t = 2 * other(e, x) + ((s & 1) ^ e.negative);
        if (distance[t] >= 0) continue;
        distance[t] = distance[s] + 1;
        queue.push(t);
      }
    }
    // A common factor 2^size makes the kernel with a = log 2 integral.
    rows.push(distance.map(d => d < 0 ? 0n : 1n << BigInt(size - d)));
  }
  return rows;
}

function dot(a, b) { return a.reduce((sum, v, i) => sum + v * b[i], 0n); }

function cosineAtLeast(product, normProductSquared, numerator, denominator) {
  if (denominator <= 0n || normProductSquared <= 0n) throw Error("undefined angle");
  const left = product * product * denominator * denominator;
  const right = numerator * numerator * normProductSquared;
  if (numerator >= 0n) return product >= 0n && left >= right;
  return product >= 0n || left <= right;
}

function checkAngles(g, active, girth) {
  const u = kernelVectors(g, active);
  const norms = u.map(v => dot(v, v));
  const w = u.map((v, s) => v.map((a, i) => a - u[s ^ 1][i]));
  const wNorms = w.map(v => dot(v, v));
  let rhoNum = 0n, rhoDen = 1n;
  for (let s = 0; s < u.length; s++) {
    const twin = dot(u[s], u[s ^ 1]);
    if (norms[s] !== norms[s ^ 1] || twin >= norms[s]) throw Error("twin angle");
    if (girth && (twin << BigInt(girth)) > BigInt(u.length) * norms[s])
      throw Error("distance bound");
    if (twin * rhoDen > rhoNum * norms[s]) {rhoNum = twin; rhoDen = norms[s];}
  }
  // sech(log 2) = 4/5. Check both cosine lower bounds before using ρ ≤ 1/2.
  const denominator = 5n * (rhoDen - rhoNum), numerator = denominator - 2n * rhoDen;
  for (const i of active) {
    const e = g.edges[i];
    for (let b = 0; b < 2; b++) {
      const s = 2 * e.x + b, t = 2 * e.y + (b ^ e.negative);
      if (!cosineAtLeast(dot(u[s], u[t]), norms[s] * norms[t], 4n, 5n))
        throw Error("one-step kernel angle");
      if (!cosineAtLeast(dot(w[s], w[t]), wNorms[s] * wNorms[t], numerator, denominator))
        throw Error("signed vector angle");
    }
  }
  return 2 * active.size;
}

function decode(g, input) {
  const bits = BigInt(input);
  return new Set(g.edges.map((e, i) => i).filter(i => (bits >> BigInt(i)) & 1n));
}

function verifyHost(g) {
  for (let x = 0; x < g.N; x++) {
    const counts = Array(g.N).fill(0);
    for (const i of g.incidence[x]) {
      const e = g.edges[i], y = other(e, x);
      for (const j of g.incidence[y]) {
        const f = g.edges[j], z = other(f, y);
        counts[z] += (e.negative ^ f.negative) ? -1 : 1;
      }
    }
    if (counts.some((v, z) => v !== (z === x ? g.n : 0))) throw Error("host signing");
  }
}

const receipt = {small: []};
for (let n = 1; n <= 3; n++) {
  const g = cube(n);
  verifyHost(g);
  const row = {n, masks: 0, balanced: 0, negative_girth: {}, lifted_edges_checked: 0};
  for (let mask = 0; mask < 2 ** g.edges.length; mask++) {
    const active = decode(g, mask), loss = switchingLoss(g, active);
    const cycle = shortestNegative(g, active), girth = cycle.length;
    if ((loss === 0) !== (girth === 0)) throw Error("switching/cycle disagreement");
    const excess = 4 * (active.size - loss) - n * g.N;
    if (excess > 0 && excess * excess > n * g.N * g.N) throw Error("spectral cap");
    row.lifted_edges_checked += checkAngles(g, active, girth);
    row.masks++;
    if (!girth) row.balanced++;
    else row.negative_girth[girth] = (row.negative_girth[girth] || 0) + 1;
  }
  receipt.small.push(row);
}
const six = cube(6);
verifyHost(six);
const mask = "0x6b9e96699ca7d77f69b696695997a4fb69b69669dee96c9b";
const active = decode(six, mask);
const lengths = [];
for (;;) {
  const c = shortestNegative(six, active);
  if (!c.length) break;
  lengths.push(c.length);
  for (const i of c) active.delete(i);
}
receipt.acyclic_six = {initial_edges: decode(six, mask).size, packed_lengths: lengths,
  balanced_remainder_edges: active.size};

function popcount(v) {
  let size = 0;
  while (v) { v &= v - 1; size++; }
  return size;
}

function replacement(g, before, kept, phase) {
  const later = [];
  for (let i = 0; i < g.n; i++) if (!(kept & (1 << i))) later.push(i);
  let earlier = kept;
  const bits = [];
  for (const i of later) {
    bits[i] = earlier;
    earlier |= 1 << i;
  }
  const active = new Set();
  for (let j = 0; j < g.edges.length; j++) {
    const {x, i} = g.edges[j];
    if (kept & (1 << i)) {
      if (before.has(j)) active.add(j);
    } else if ((popcount(x & bits[i]) & 1) === ((phase >> i) & 1)) active.add(j);
  }
  return active;
}

function rootedNegative(g, active, root, axes, maxLength) {
  const visited = new Set([root]);
  function extend(x, length, sign) {
    for (const i of g.incidence[x]) {
      const e = g.edges[i];
      if (!(axes & (1 << e.i)) || !active.has(i)) continue;
      const y = other(e, x), next = sign ^ e.negative;
      if (y === root && length >= 2 && next) return true;
      if (length + 1 >= maxLength || visited.has(y)) continue;
      visited.add(y);
      if (extend(y, length + 1, next)) return true;
      visited.delete(y);
    }
    return false;
  }
  return extend(root, 0, 0);
}

const three = cube(3), table = [], full = (1 << three.n) - 1;
const square = new Set();
for (let mask = 0; mask < 2 ** three.edges.length; mask++) {
  const active = decode(three, mask), girth = shortestNegative(three, active).length;
  table[mask] = {active, girth};
  if (girth !== 4) square.add(mask);
}
let replacements = 0, phaseChecks = 0;
for (const mask of square) {
  const before = table[mask].active;
  for (let kept = 0; kept <= full; kept++) {
    let totalSize = 0;
    for (let phase = 0; phase <= full; phase++) {
      const after = replacement(three, before, kept, phase);
      let code = 0; for (const i of after) code |= 1 << i;
      if (!square.has(code)) throw Error("introduced a square");
      if (popcount(kept) <= 1 && table[code].girth) throw Error("negative cycle with one kept row");
      totalSize += after.size;
      replacements++;
    }
    const oldCount = [...before].filter(i => (kept & (1 << three.edges[i].i)) !== 0).length;
    const oneHalf = (three.n - popcount(kept)) * (three.N / 4);
    if (totalSize !== (full + 1) * (oldCount + oneHalf)) throw Error("replacement mean");
    phaseChecks++;
  }
}
receipt.replacement = {graphs: square.size, masks_and_phases: replacements, phase_means: phaseChecks};

const original = decode(six, mask);
const triples = Array.from({length: 64}, (_, s) => s).filter(s => popcount(s) === 3);
let successes = 0, pairs = 0;
for (let x = 0; x < six.N; x++) {
  const flags = new Set(triples.filter(s => rootedNegative(six, original, x, s, 6)));
  successes += flags.size;
  for (const s of flags) if (flags.has(63 ^ s)) pairs++;
}
receipt.acyclic_six.rooted_hexagon_faces = successes;
receipt.acyclic_six.rooted_disjoint_face_pairs = pairs;
receipt.acyclic_six.total_ordered_samples_each = 64 * 20;
receipt.acyclic_six.roots_with_two_disjoint_hexagons = Array.from({length: 64}, (_, x) =>
  triples.some(s => rootedNegative(six, original, x, s, 6) &&
    rootedNegative(six, original, x, 63 ^ s, 6))).filter(Boolean).length;

function detourGeometry(g) {
  const at = (x, i) => g.incidence[x].find(index => g.edges[index].i === i);
  const faces = [];
  for (let i = 0; i < g.n; i++) for (let j = i + 1; j < g.n; j++) {
    for (let x = 0; x < g.N; x++) {
      if (x & ((1 << i) | (1 << j))) continue;
      const next = x ^ (1 << i), opposite = next ^ (1 << j), last = x ^ (1 << j);
      faces.push({x, boundaries: [at(x, i), at(next, j), at(opposite, i), at(last, j)]});
    }
  }
  const detours = g.edges.map(({x, y, i}) => {
    const paths = [];
    for (let j = 0; j < g.n; j++) if (j !== i) {
      paths.push([at(x, j), at(x ^ (1 << j), i), at(y, j)]);
    }
    return paths;
  });
  return {faces, detours};
}

function checkDetours(g, geom, active, girth) {
  const options = geom.detours.map((paths, i) => active.has(i) ? [] :
    paths.filter(path => path.every(e => active.has(e))));
  const saturated = g.edges.every((_, i) => active.has(i) || options[i].length > 0);
  let even = 0, certified = 0;
  for (const {x, boundaries} of geom.faces) {
    const occupancy = boundaries.reduce((n, e) => n + Number(active.has(e)), 0);
    if (occupancy % 2) continue;
    even++;
    if (boundaries.some(e => !active.has(e) && !options[e].length)) continue;
    let position = x, sign = 0, length = 0;
    const axes = new Set();
    for (const index of boundaries) {
      const current = g.edges[index];
      const path = active.has(index) ? [index] :
        (position === current.x ? options[index][0] : [...options[index][0]].reverse());
      for (const step of path) {
        const e = g.edges[step];
        if (position !== e.x && position !== e.y) throw Error("broken detour");
        position = other(e, position);
        sign ^= e.negative; length++; axes.add(e.i);
      }
    }
    if (position !== x || !sign || length !== 12 - 2 * occupancy ||
        axes.size > 6 - occupancy || !girth || girth > length) throw Error("detour certificate");
    certified++;
  }
  if (saturated && girth !== 4 && ((girth === 0) !== (even === 0) ||
      (even > 0 && (girth > 12 || even !== certified)))) throw Error("saturation equivalence");
  return {saturated, even, certified};
}
const geom3 = detourGeometry(three);
let saturated3 = 0, balancedSaturated3 = 0, supportedEvenFaces3 = 0;
for (const mask of square) {
  const {active, girth} = table[mask];
  const result = checkDetours(three, geom3, active, girth);
  if (result.saturated) {
    saturated3++;
    if (!girth) balancedSaturated3++;
  }
  supportedEvenFaces3 += result.certified;
}
receipt.detours = {square_free_Q3: square.size, saturated_Q3: saturated3,
  balanced_saturated_Q3: balancedSaturated3, certified_even_faces_Q3: supportedEvenFaces3,
  acyclic_six: checkDetours(six, detourGeometry(six), original, shortestNegative(six, original).length)};

console.log(JSON.stringify(receipt, null, 2));
