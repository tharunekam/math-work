import { readFileSync } from 'node:fs';
import { deepStrictEqual } from 'node:assert';

const graph = [
  2360, 2416, 2528, 4801, 4739, 4615, 9230, 9244,
  25095, 34104, 19136, 37895, 26680, 37312, 38144, 27136
];
const regular = [1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1];

function requireTrue(condition, message) {
  if (!condition) throw Error(message);
}
function total(values) {
  return values.reduce((a, b) => a + b, 0);
}
function bareiss(matrix) {
  const a = matrix.map(row => row.map(BigInt));
  let sign = 1n;
  let prior = 1n;
  for (let k = 0; k + 1 < a.length; ++k) {
    let pivot = k;
    while (pivot < a.length && a[pivot][k] === 0n) ++pivot;
    if (pivot === a.length) return 0n;
    if (k !== pivot) {
      [a[k], a[pivot]] = [a[pivot], a[k]];
      sign = -sign;
    }
    for (let i = k + 1; i < a.length; ++i) {
      for (let j = k + 1; j < a.length; ++j) {
        const numerator = a[k][k] * a[i][j] - a[i][k] * a[k][j];
        requireTrue(numerator % prior === 0n, "fraction-free elimination");
        a[i][j] = numerator / prior;
      }
    }
    prior = a[k][k];
  }
  return sign * a.at(-1).at(-1);
}
const adjacency = graph.map(mask => regular.map((_, j) => (mask >> j) & 1));
requireTrue(total(adjacency.map(total)) === 82, "undirected edge count");
for (let i = 0; i < 16; ++i) {
  requireTrue(adjacency[i][i] === 0, "loop");
  requireTrue(total(adjacency[i].map((a, j) => a * regular[j])) === 21, "regular measure");
  for (let j = 0; j < 16; ++j) {
    requireTrue(adjacency[i][j] === adjacency[j][i], "symmetric rows");
    if (adjacency[i][j]) requireTrue((graph[i] & graph[j]) === 0, "triangle");
  }
}
requireTrue(total(regular) === 62, "regular total");
const determinant = bareiss(adjacency);
const denominator = Number(determinant > 0n ? determinant : -determinant);
requireTrue(denominator === 21, "determinant");
const adjugate = regular.map((_, i) => regular.map((__, j) => {
  const minor = adjacency.filter((_, h) => h !== j).map(row => row.filter((_, k) => k !== i));
  const cofactor = bareiss(minor) * ((i + j) % 2 === 0 ? 1n : -1n);
  return Number(determinant > 0n ? cofactor : -cofactor);
}));
for (let i = 0; i < 16; ++i) for (let j = 0; j < 16; ++j) {
  requireTrue(total(adjacency[i].map((a, k) => a * adjugate[k][j])) === (i === j ? denominator : 0), "inverse");
}
const maximal = [];
for (let mask = 0; mask < 65536; ++mask) {
  if (graph.every((row, i) => Boolean(mask & row) !== Boolean(mask & (1 << i)))) maximal.push(mask);
}
requireTrue(maximal.length === 30, "maximal independent sets");

function capacities(n, b) {
  const slack = 62 * b - 21 * n;
  const order = regular.map((_, i) => i).sort((i, j) => regular[j] - regular[i]);
  const numerator = adjugate.map(row => b * total(row));
  const points = [];
  let tested = 0;
  function visit(j, remaining) {
    if (j === 16) {
      if (remaining !== 0) return;
      ++tested;
      if (numerator.some(x => x < 0 || x % denominator !== 0)) return;
      const z = numerator.map(x => x / denominator);
      requireTrue(total(z) === n, "capacity total");
      if (maximal.some(mask => total(z.map((x, i) => x * ((mask >> i) & 1))) > b)) return;
      points.push(z);
      return;
    }
    const i = order[j];
    const greatest = Math.floor(remaining / regular[i]);
    for (let t = 0; t <= greatest; ++t) {
      visit(j + 1, remaining - t * regular[i]);
      if (t < greatest) for (let h = 0; h < 16; ++h) numerator[h] -= adjugate[h][i];
    }
    for (let h = 0; h < 16; ++h) numerator[h] += greatest * adjugate[h][i];
  }
  if (slack >= 0) visit(0, slack);
  return {tested, points};
}

// At optimum all but at most one class can be full or empty. Enumerate the
// full classes and the possible residual and check the returned half literally.
function minimum(z, mass, scale) {
  const sites = regular.map((_, i) => i).filter(i => z[i] > 0);
  const w = sites.map(i => scale * z[i]);
  const nb = sites.map(i => sites.reduce((a, j, k) => a | (adjacency[i][j] << k), 0));
  const count = 1 << sites.length;
  const weights = new Uint16Array(count);
  const edges = new Uint16Array(count);
  for (let mask = 1; mask < count; ++mask) {
    const low = mask & -mask;
    const i = 31 - Math.clz32(low);
    const earlier = mask ^ low;
    weights[mask] = weights[earlier] + w[i];
    edges[mask] = edges[earlier] + w[i] * weights[earlier & nb[i]];
  }
  let best = Infinity;
  let saved;
  for (let full = 0; full < count; ++full) {
    const rest = mass - weights[full];
    if (rest < 0 || edges[full] > best) continue;
    if (rest === 0) {
      if (edges[full] < best) { best = edges[full]; saved = [full, -1, 0]; }
      continue;
    }
    let unused = (count - 1) ^ full;
    while (unused) {
      const low = unused & -unused;
      unused ^= low;
      const i = 31 - Math.clz32(low);
      if (w[i] < rest) continue;
      const cost = edges[full] + rest * weights[full & nb[i]];
      if (cost < best) { best = cost; saved = [full, i, rest]; }
    }
  }
  const [mask, pivot, rest] = saved;
  const half = Array(16).fill(0);
  for (let k = 0; k < sites.length; ++k) if (mask >> k & 1) half[sites[k]] = w[k];
  if (pivot >= 0) half[sites[pivot]] = rest;
  requireTrue(total(half) === mass && half.every((x, i) => 0 <= x && x <= scale*z[i]), "half capacity");
  let cost = 0;
  for (let i = 0; i < 16; ++i) for (let j = 0; j < i; ++j) cost += adjacency[i][j] * half[i] * half[j];
  requireTrue(cost === best, "physical cost");
  return {units: best, half};
}

function verify() {
  const basis = [];
  let finite;
  for (let k = 0; k <= 13; ++k) {
    const n = 23 + 3 * k, b = 8 + k;
    if (k > 0) requireTrue(basis[k-1].b*n - basis[k-1].n*b === 1, "neighboring determinant");
    const {tested, points} = capacities(n, b);
    requireTrue(points.length > 0, "generator is attained");
    const full = points.filter(row => row.every(x => x > 0));
    basis.push({n,b,slack_total:62*b-21*n,slack_vectors:tested,valid:points.length,
      positive:full.length,witness:full[0] ?? points[0]});
    if (!k) finite = points;
  }
  const all = [ {}, {} ], full = [ {}, {} ], examples = [null, null];
  const census = [];
  function count(hist, key) { hist[key] = (hist[key] ?? 0) + 1; }
  for (const z of finite) {
    const floor = minimum(z, 11, 1);
    const twice = minimum(z, 23, 2);
    [floor,twice].forEach((answer, j) => {
      count(all[j],answer.units);
      if (z.every(x => x > 0)) count(full[j], answer.units);
      if (!examples[j] || examples[j].units < answer.units) examples[j] = {weight:z,...answer};
    });
    census.push([z,floor.units,floor.half,twice.units,twice.half]);
  }
  requireTrue(finite.length===950 && Math.max(...Object.keys(all[0]).map(Number))===7, "order 23 maximum");
  requireTrue(Math.max(...Object.keys(full[0]).map(Number))===6 && Math.max(...Object.keys(all[1]).map(Number))===34, "secondary extrema");
  return {summary:{graph_rows:graph,regular_weights:regular,adjacency_determinant:Number(determinant),
    maximal_independent_sets:maximal,unimodular_generators:basis,integral_histogram:all[0],
    doubled_cost_histogram:all[1],full_integral_histogram:full[0],full_doubled_cost_histogram:full[1],
    maximizing_examples:examples},census};
}
function witnessTape(census) {
  function digits(row) {
    requireTrue(row.every(x => x >= 0 && x < 36), "base-36 digit bounds");
    return row.map(x => x.toString(36)).join("");
  }
  return ["capacity\tintegral_edges\tintegral_half\tdoubled_edges\tdoubled_half",
    ...census.map(([z, edges, x, e2, y]) => [digits(z),edges,digits(x),e2,digits(y)].join("\t"))
  ].join("\n") + "\n";
}

const actual = verify();
const expected = JSON.parse(readFileSync(new URL("summary.json",import.meta.url),"utf8"));
deepStrictEqual(actual.summary,expected);
deepStrictEqual(witnessTape(actual.census),readFileSync(new URL("witnesses.tsv",import.meta.url),"utf8"));
console.log(JSON.stringify({positive:true,capacities:actual.census.length,
  integral:actual.summary.integral_histogram,generators:actual.summary.unimodular_generators.length}));
