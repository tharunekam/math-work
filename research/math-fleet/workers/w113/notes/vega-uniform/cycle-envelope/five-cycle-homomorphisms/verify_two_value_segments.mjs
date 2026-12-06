import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function verifyTwoLevel(rows, supportMaps, isos, segments) {
  const vertices = mask => rows.map((_, i) => i).filter(i => (mask >> i) & 1);
  const bits = v => v.reduce((m, i) => m | (1 << i), 0);
  const move = (mask, f) => bits(vertices(mask).map(i => f[i]));
  const edge = (i, j) => (rows[i] >> j) & 1;
  const key = (m, a) => m + '/' + a;
  function require(condition, category) {
    if (!condition) throw Error(category);
  }

  function isIsomorphism(source, target, f) {
    const v = vertices(source);
    require(f.length === rows.length, 'Isomorphism domain');
    require(v.every(i => Number.isInteger(f[i]) && f[i] >= 0 && f[i] < rows.length),
      'Isomorphism image label');
    require(move(source, f) === target && v.length === vertices(target).length,
      'Vertex bijection');
    for (const i of v) for (const j of v) {
      require(edge(i, j) === edge(f[i], f[j]), 'Original adjacency in both directions');
    }
  }

  const certified = new Set(), seen = new Set();
  const total = {
    physical_source_supports: 0, induced_isomorphism_types: 0,
    original_unordered_partitions: 0, certified_partition_types: 0,
    physical_intervals: 0, original_half_vectors: 0, mixed_edge_checks: 0,
    strict_internal_endpoint_checks: 0, maximum_knot_denominator: 0,
    intervals_per_line: {}, saturating_endpoint_witness_supports: 0,
    least_positive_energy_slack: null
  };
  const equality = new Set();
  let least = null;
  function recordSlack(num, den) {
    if (num > 0n && (least === null || least[0] * den > num * least[1])) least = [num, den];
  }
  function gcd(a, b) {
    while (b !== 0n) [a, b] = [b, a % b];
    return a;
  }
  for (const m of isos.reps) {
    for (const f of isos.groups[m]) isIsomorphism(m, m, f);
    require(isos.groups[m].length > 0, 'Empty symmetry list');
  }
  total.induced_isomorphism_types = new Set(isos.reps).size;

  function reconstruct(m, a, t, d, s, p) {
    const v = vertices(m), b = m ^ a, na = vertices(a).length, nb = vertices(b).length;
    const den = BigInt(2 * d * na * nb);
    const cap = rows.map((_, i) => {
      if ((a >> i) & 1) return BigInt(2 * (d - t) * nb);
      if ((b >> i) & 1) return BigInt(2 * t * na);
      return 0n;
    });
    require((s & m) === s && (p === -1 || (v.includes(p) && !((s >> p) & 1))),
      'Full set and optional pivot');
    const x = cap.map((value, i) => ((s >> i) & 1) ? value : 0n);
    if (p !== -1) x[p] = den / 2n - x.reduce((l, r) => l + r, 0n);
    require(x.every((value, i) => value >= 0n && value <= cap[i]), 'Coordinate box');
    require(cap.reduce((l, r) => l + r, 0n) === den, 'Capacity normalization');
    require(2n * x.reduce((l, r) => l + r, 0n) === den, 'Physical half mass');
    const degree = rows.map((row, i) =>
      x.reduce((sum, value, j) => sum + (edge(i, j) ? value : 0n), 0n));
    const ordered = x.reduce((sum, value, i) => sum + value * degree[i], 0n);
    const slack = den * den - 25n * ordered;
    require(slack >= 0n, 'Diagonal energy');
    recordSlack(slack, 50n * den * den);
    if (t > 0 && t < d) {
      require(slack > 0n, 'Strict interior knot');
      total.strict_internal_endpoint_checks++;
    } else if (slack === 0n) {
      // This chosen selector attains the bound; the separate center census
      // decides whether the minimum at that face actually equals the bound.
      equality.add(t === 0 ? a : b);
    }
    total.original_half_vectors++;
    total.maximum_knot_denominator = Math.max(total.maximum_knot_denominator, d);
    return {x, degree, den, slack};
  }

  for (const [m, a, intervals] of segments) {
    require(isos.reps.includes(m) && (a & m) === a && a !== 0 && a !== m,
      'Partition representative');
    require(!certified.has(key(m, a)) && intervals.length > 0, 'Nonempty unique certificate');
    certified.add(key(m, a));
    total.certified_partition_types++;
    total.intervals_per_line[intervals.length] = (total.intervals_per_line[intervals.length] ?? 0) + 1;
    let previous = [0, 1];
    for (const [l, L, r, R, sl, pl, sr, pr] of intervals) {
      require([l, L, r, R, sl, pl, sr, pr].every(Number.isSafeInteger), 'Integer data');
      require(L > 0 && R > 0 && 0 <= l && r <= R && l * R < r * L, 'Ordered interval');
      require(previous[0] * L === previous[1] * l, 'Exact interval adjacency');
      const x = reconstruct(m, a, l, L, sl, pl);
      const y = reconstruct(m, a, r, R, sr, pr);
      const orderedCross = x.degree.reduce((sum, value, i) => sum + value * y.x[i], 0n);
      const crossSlack = x.den * y.den - 25n * orderedCross;
      require(crossSlack >= 0n, 'Mixed energy');
      recordSlack(crossSlack, 50n * x.den * y.den);
      require(x.slack + y.slack + crossSlack > 0n, 'Strict open interval');
      previous = [r, R];
      total.physical_intervals++;
      total.mixed_edge_checks++;
    }
    require(previous[0] === previous[1], 'Right endpoint of full segment');
  }

  for (const {support} of supportMaps.maps) {
    const {r, f} = isos.images[support];
    require(isos.reps.includes(r), 'Registered isomorphism target');
    isIsomorphism(support, r, f);
    total.physical_source_supports++;
    for (let a = (support - 1) & support; a; a = (a - 1) & support) {
      if (a >= (support ^ a)) continue;
      const repA = move(a, f);
      let found = false;
      for (const h of isos.groups[r]) {
        const z = move(repA, h);
        for (const color of [z, r ^ z]) {
          if (certified.has(key(r, color))) {
            seen.add(key(r, color));
            found = true;
          }
        }
      }
      require(found, 'Uncovered original coloring');
      total.original_unordered_partitions++;
    }
  }
  require(seen.size === certified.size, 'Unused partition trace');
  total.saturating_endpoint_witness_supports = equality.size;
  const common = gcd(...least);
  total.least_positive_energy_slack = least.map(x => (x / common).toString());
  return total;
}

const read = path => readFileSync(new URL(path, import.meta.url), 'utf8');
const sha256 = source => createHash('sha256').update(source).digest('hex');
const graph = read('../../../c00-sharpness/C00PrimitiveGuard.lean');
const residual = read('six-positive-templates.json');
const isos = read('two-value-isomorphisms.json');
const trace = read('two-value-segments.json');
if (sha256(graph) !== '680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b' ||
    sha256(residual) !== 'aef2a43e97b270eb444249b27778abcf1e142812c03dc41b444f74a767cf199d' ||
    sha256(isos) !== '694c5de7be84b365c285e5d33d73c24c3c7f437d90570f448b6a5873622b06a5' || sha256(trace) !== '7a2922d22d8f82368bb790c358e424967bf6a6458c03f702c76e5f3a2f7c7fc3') {
  throw Error('Graph or certificate source changed');
}
const rawRows = graph.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
const rows = [...rawRows.matchAll(/\| \d+ => (\d+)/g)].map(m => Number(m[1]));
const result = verifyTwoLevel(rows, JSON.parse(residual), JSON.parse(isos), JSON.parse(trace));
if (JSON.stringify(result) !== JSON.stringify(JSON.parse(read('two-value-verdict.json')))) {
  throw Error('Verdict readback disagrees');
}
console.log(JSON.stringify(result, null, 2));
