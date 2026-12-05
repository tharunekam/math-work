// Ternary quadratic constraints for the weighted cap in PG(6,3).
// Labels encode seven base-three coordinates, least significant digit first.
export function vector(label) {
  const coords = [];
  for (let i = 0; i < 7; i++) {
    coords.push(label % 3);
    label = Math.floor(label / 3);
  }
  return coords;
}
function opposite(label) {
  return vector(label).reduce((s, a, i) => s + ((3 - a) % 3) * 3 ** i, 0);
}
export const directions = Array.from({length: 2186}, (_, i) => i + 1)
  .filter(label => label < opposite(label));
const mod = x => ((x % 3) + 3) % 3;
const dot = (a, b) => mod(a.reduce((z, x, i) => z + x * b[i], 0));

export function column(label, includeTotal) {
  const v = vector(label);
  const out = includeTotal ? [1] : [];
  for (let i = 0; i < 7; i++) {
    for (let j = i; j < 7; j++) out.push(v[i] * v[j] % 3);
  }
  return out;
}

// Record the nullspace of the free-direction rows in at most 29 columns.
// An obstructing coefficient vector can be checked against the original
// assignments without reproducing the elimination.
export function feasibility(rows, includeTotal) {
  if (!Array.isArray(rows) || rows.length !== directions.length) throw Error('Supply all 1093 directions.');
  const supplied = new Map();
  for (const row of rows) {
    if (!Array.isArray(row) || row.length !== 2) throw Error('Expected [direction, residue-or-null].');
    const [label, residue] = row;
    if (supplied.has(label) || ![null, 0, 1, 2].includes(residue)) throw Error('Invalid direction or residue.');
    supplied.set(label, residue);
  }
  const size = includeTotal ? 29 : 28;
  const basis = Array(size).fill(null);
  const target = Array(size).fill(0);
  const free = [];
  const subtract = (a, b, t) => a.map((x, i) => mod(x - t * b[i]));
  for (const label of directions) {
    if (!supplied.has(label)) throw Error('Missing canonical direction ' + label);
    const residue = supplied.get(label);
    const original = column(label, includeTotal);
    if (residue !== null) {
      for (let i = 0; i < size; i++) target[i] = mod(target[i] - residue * original[i]);
      continue;
    }
    free.push(label);
    let row = original;
    for (let i = 0; i < size; i++) {
      if (basis[i] && row[i]) row = subtract(row, basis[i], row[i]);
    }
    const p = row.findIndex(x => x !== 0);
    if (p === -1) continue;
    const factor = row[p];
    row = row.map(x => x * factor % 3);
    for (let i = 0; i < size; i++) {
      if (basis[i] && basis[i][p]) basis[i] = subtract(basis[i], row, basis[i][p]);
    }
    basis[p] = row;
  }
  const rank = basis.filter(Boolean).length;
  for (let k = 0; k < size; k++) {
    if (basis[k]) continue;
    const coeff = Array(size).fill(0);
    coeff[k] = 1;
    for (let p = 0; p < size; p++) if (basis[p]) coeff[p] = mod(-basis[p][k]);
    const obstruction = dot(coeff, target);
    if (!obstruction) continue;
    if (!free.every(d => dot(coeff, column(d, includeTotal)) === 0)) throw Error('Invalid vanishing locus.');
    const fixedWeight = mod([...supplied].reduce((s, [d, r]) =>
      r === null ? s : s + r * dot(coeff, column(d, includeTotal)), 0));
    if (mod(-fixedWeight) !== obstruction) throw Error('Invalid prescribed weight.');
    return {free: free.length, rank, dimension: size, feasible_relaxation: false,
      separating_coefficients: coeff, fixed_weighted_value: fixedWeight};
  }
  return {free: free.length, rank, dimension: size, feasible_relaxation: true};
}

// Over F3, every homogeneous quadratic is diagonalizable with coefficients
// 0, 1 and 2. Compute all fiber sizes for the 35 nonconstant diagonal types.
export function maxima() {
  const best = [0, 0, 0];
  const witnesses = [null, null, null];
  let types = 0;
  for (let pos = 0; pos <= 7; pos++) for (let neg = 0; pos + neg <= 7; neg++) {
    if (pos + neg === 0) continue;
    types++;
    let counts = [1, 0, 0];
    for (const a of [...Array(pos).fill(1), ...Array(neg).fill(2), ...Array(7 - pos - neg).fill(0)]) {
      counts = counts.map((c, s) => c + 2 * counts[mod(s - a)]);
    }
    if (counts.reduce((a, b) => a + b, 0) !== 2187) throw Error('Ternary histogram mismatch.');
    for (let s = 0; s < 3; s++) {
      const points = (counts[s] - Number(s === 0)) / 2;
      if (points > best[s]) { best[s] = points; witnesses[s] = [pos, neg]; }
    }
  }
  return {diagonal_types: types, maximum_by_value: best, witness_plus_minus: witnesses};
}

export function catalogueOnly(spec) {
  const enc = v => v.reduce((r, a) => 3 * r + a, 0);
  function add(a, b) {
    let r = 0;
    for (let s = 1; s < 2187; s *= 3) r += ((Math.floor(a / s) % 3 + Math.floor(b / s) % 3) % 3) * s;
    return r;
  }
  const fixedLong = new Set();
  for (const [i, j, k] of spec.specification) {
    const pts = [[i, 0], [j, 0], [k, 1]].map(([x, t]) =>
      enc([...spec.rows[x], (spec.phases[x] + t) % 3]));
    if (add(pts[0], add(pts[1], pts[2])) === 0) throw Error('Expected a long catalogue orbit.');
    for (let b = 1; b < 3; b++) for (let a = 0; a < b; a++) {
      const delta = add(pts[a], opposite(pts[b]));
      fixedLong.add(Math.min(delta, opposite(delta)));
    }
  }
  if (spec.specification.length !== 36 || fixedLong.size !== 108) throw Error('Wrong specimen.');
  const rows = directions.map(d => [d, fixedLong.has(d) ? 0 : null]);
  return {known_long: fixedLong.size, gram: feasibility(rows, false), gram_and_total: feasibility(rows, true)};
}

export function regression() {
  const rows = f => directions.map(d => [d, f(d, vector(d))]);
  const all = rows(() => null);
  const zeroLocus = rows((d, v) => v[0] * v[1] % 3 === 0 ? null : Number(d === 4));
  const levelLocus = rows((d, v) => v[0] !== 0 ? null : Number(d === 3));
  const out = {
    histogram: maxima(), all_free: [feasibility(all, false), feasibility(all, true)],
    split_quadric_boundary: feasibility(zeroLocus, false),
    affine_level_boundary: [feasibility(levelLocus, false), feasibility(levelLocus, true)]
  };
  if (JSON.stringify(out.histogram.maximum_by_value) !== '[607,729,729]' ||
      out.histogram.diagonal_types !== 35 ||
      out.all_free[0].rank !== 28 || out.all_free[1].rank !== 29 ||
      out.split_quadric_boundary.free !== 607 || out.split_quadric_boundary.rank !== 27 ||
      out.split_quadric_boundary.feasible_relaxation || out.affine_level_boundary[0].rank !== 28 ||
      !out.affine_level_boundary[0].feasible_relaxation || out.affine_level_boundary[1].free !== 729 ||
      out.affine_level_boundary[1].rank !== 28 || out.affine_level_boundary[1].feasible_relaxation) {
    throw Error('Unexpected ternary rank or boundary case.');
  }
  return out;
}

import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [mode, path] = process.argv.slice(2);
  let output;
  if (mode === '--self-test' && !path) output = regression();
  else if (mode === '--rows' && path) {
    const rows = JSON.parse(readFileSync(path, 'utf8'));
    output = {gram: feasibility(rows, false), gram_and_total: feasibility(rows, true)};
  } else if (mode === '--catalogue' && path) {
    output = catalogueOnly(JSON.parse(readFileSync(path, 'utf8')).catalogue);
  } else {
    throw Error('Use --self-test, --rows ALL_DIRECTION_RESIDUES.json or --catalogue signed-input-39.json.');
  }
  console.log(JSON.stringify(output, null, 2));
}
