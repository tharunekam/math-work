import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function verifyThreeValueNine(rows, sourceList, isos, trace) {
  const vertices = m => rows.map((_, i) => i).filter(i => (m >> i) & 1);
  const move = (m, f) => vertices(m).reduce((a, i) => a | (1 << f[i]), 0);
  const id = (m, a, b) => [m, a, b].join('/');
  const total = v => v.reduce((a, b) => a + b, 0n);
  const uniform = m => rows.map((_, i) => BigInt((m >> i) & 1));
  const keyset = new Set(), used = new Set();
  const output = {original_supports: 0, original_order_cones: 0, original_three_partitions: 0,
    order_cone_orbits: 0, triangular_leaves: 0, midpoint_splits: 0, balanced_edge_splits: 0,
    original_half_vectors: 0, mixed_controls: 0, strict_full_support_diagonals: 0, maximum_depth: 0};
  function need(value, message) {
    if (!value) throw Error(message);
  }
  function gcd(a, b) {
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function normalized(v) {
    const g = v.reduce(gcd);
    return v.map(x => x / g);
  }
  function isomorphism(from, to, f) {
    const v = vertices(from);
    need(v.every(i => Number.isInteger(f[i]) && vertices(to).includes(f[i])), 'Image vertex');
    need(move(from, f) === to && v.length === vertices(to).length, 'Vertex bijection');
    for (const i of v) for (const j of v) {
      need(((rows[i] >> j) & 1) === ((rows[f[i]] >> f[j]) & 1), 'Original edge in both directions');
    }
  }
  function selector(c, s, p, m) {
    const denominator = 2n * total(c);
    need((s & m) === s && (p < 0 || ((m >> p) & 1) && !((s >> p) & 1)), 'Physical labels');
    const x = c.map((v, i) => ((s >> i) & 1) ? 2n * v : 0n);
    if (p >= 0) x[p] = denominator / 2n - total(x);
    need(x.every((value, i) => value >= 0n && value <= 2n * c[i]), 'Physical box');
    need(2n * total(x) === denominator, 'Half mass');
    const degree = rows.map(row => total(x.map((value, j) => ((row >> j) & 1) ? value : 0n)));
    const diagonal = total(x.map((value, i) => value * degree[i]));
    const slack = denominator ** 2n - 25n * diagonal;
    need(slack >= 0n, 'Diagonal energy');
    if (vertices(m).every(i => c[i] > 0n)) {
      need(slack > 0n, 'Strict full-support diagonal');
      output.strict_full_support_diagonals++;
    }
    output.original_half_vectors++;
    return {x, degree, denominator};
  }
  function visit(m, root, capacities, node, depth) {
    output.maximum_depth = Math.max(output.maximum_depth, depth);
    if (node.length === 6 && node.every(Number.isInteger)) {
      const endpoints = capacities.map((c, i) => selector(c, node[2*i], node[2*i+1], m));
      for (let i = 0; i < 3; i++) for (let j = i+1; j < 3; j++) {
        const x = endpoints[i], y = endpoints[j];
        const cross = total(x.degree.map((v, k) => v * y.x[k]));
        need(25n * cross <= x.denominator * y.denominator, 'Mixed energy');
        output.mixed_controls++;
      }
      // With no full-support vertex a convex combination is supported on the
      // second proper root mask. Every full-support combination thus has a
      // positive coefficient at a strictly sparse diagonal.
      need(capacities.every(c => vertices(m).every(i => c[i] > 0n) ||
        c.every((v, i) => v === 0n || ((root >> i) & 1))), 'Nested support preservation');
      output.triangular_leaves++;
      return;
    }
    const [i,j] = node;
    need(Number.isInteger(i) && Number.isInteger(j) && i >= 0 && i < j && j < 3, 'Edge split');
    const a = capacities[i], b = capacities[j], A = total(a), B = total(b);
    const special = node[2] === 'sum';
    need(node.length === (special ? 5 : 4), 'Split arity');
    const z = normalized(a.map((x, k) => special ? x + b[k] : x * B + b[k] * A));
    const left = capacities.slice(), right = capacities.slice();
    if (special) {
      left[j] = z;
      right[i] = z;
      output.balanced_edge_splits++;
    } else {
      left[i] = z;
      right[j] = z;
      output.midpoint_splits++;
    }
    visit(m, root, left, node[special ? 3 : 2], depth + 1);
    visit(m, root, right, node[special ? 4 : 3], depth + 1);
  }
  for (const [m, a, b, triangle] of trace) {
    need([2037,2041].includes(m) && a > 0 && a !== b && b !== m &&
      (a & b) === a && (b & m) === b && !keyset.has(id(m,a,b)), 'Canonical order cone');
    keyset.add(id(m,a,b));
    visit(m, b, [uniform(a), uniform(b), uniform(m)], triangle, 0);
  }
  output.order_cone_orbits = keyset.size;
  for (const m of [2037,2041]) for (const f of isos.groups[m]) isomorphism(m, m, f);
  for (const {support: m} of sourceList.maps) {
    if (vertices(m).length !== 9) continue;
    const {r, f} = isos.images[m];
    isomorphism(m, r, f);
    output.original_supports++;
    for (let b = (m-1)&m; b; b = (b-1)&m) for (let a = (b-1)&b; a; a = (a-1)&b) {
      const A = move(a, f), B = move(b, f);
      const hits = isos.groups[r].map(h => id(r, move(A,h), move(B,h))).filter(k => keyset.has(k));
      need(hits.length > 0, 'Uncovered original order cone');
      for (const hit of hits) used.add(hit);
      output.original_order_cones++;
    }
  }
  need(used.size === keyset.size, 'Unused trace');
  output.original_three_partitions = output.original_order_cones / 6;
  return output;
}

const read = name => readFileSync(new URL(name, import.meta.url), 'utf8');
const hash = text => createHash('sha256').update(text).digest('hex');
const g = read('../../../c00-sharpness/C00PrimitiveGuard.lean');
const s = read('six-positive-templates.json'), i = read('two-value-isomorphisms.json');
const t = read('nine-three-value-triangles.json');
if (hash(g) !== '680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b' ||
    hash(s) !== 'aef2a43e97b270eb444249b27778abcf1e142812c03dc41b444f74a767cf199d' ||
    hash(i) !== '694c5de7be84b365c285e5d33d73c24c3c7f437d90570f448b6a5873622b06a5' || hash(t) !== '9ae4dd0e6fece550e4568689565237c9eccc0ef0718afd1c43595c608b0ae630') throw Error('Source digest');
const rows = [...g.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)]
  .map(m => Number(m[1]));
const result = verifyThreeValueNine(rows, JSON.parse(s), JSON.parse(i), JSON.parse(t));
if (JSON.stringify(result) !== JSON.stringify(JSON.parse(read('nine-three-value-verdict.json')))) {
  throw Error('Recorded verdict differs');
}
console.log(JSON.stringify(result, null, 2));
