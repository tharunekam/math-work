import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { resolve } from 'node:path';

const original = [1, 3, 9, 27, 81, 243, 363, 398, 440, 427, 313, 133];
const dimension = 6;
const order = 3 ** dimension;
const digits = Array.from({length: order}, (_, x) =>
  Array.from({length: dimension}, (_, i) => Math.floor(x / 3 ** i) % 3));

function encode(values) {
  return values.reduceRight((acc, v) => 3 * acc + (v + 3) % 3, 0);
}

function negative(x) { return encode(digits[x].map(a => -a)); }
function representative(x) { return Math.min(x, negative(x)); }
function sum(a, b) { return encode(digits[a].map((v, i) => v + digits[b][i])); }
function dot(a, b) { return digits[a].reduce((s, x, i) => s + x * digits[b][i], 0) % 3; }
const normals = Array.from({length: order - 1}, (_, i) => i + 1)
  .filter(f => f === representative(f));
function check(condition, message) { if (!condition) throw Error(message); }

function rankWitness(rows) {
  const basis = new Map();
  const independent = [];
  for (const {f, signs} of rows) {
    let row = signs.map(x => (x + 5) % 5);
    for (let col = 0; col < row.length; col++) {
      const r = row[col];
      if (!r) continue;
      const pivot = basis.get(col);
      if (pivot) {
        row = row.map((x, j) => (x + 25 - r * pivot[j]) % 5);
      } else {
        const inv = [0, 1, 3, 2, 4][r];
        basis.set(col, row.map(x => x * inv % 5));
        independent.push(f);
        break;
      }
    }
  }
  return independent;
}

export function checkSection(section, exhaustivePhases = true) {
  const B = section.second_medium;
  const rays = section.projective_directions;
  const inside = [...original, 13, B];
  const weights = [4, 4, 4, ...Array(9).fill(1), 3, 3];
  const m = rays.length;
  check([41, 136, 459].includes(B), 'unknown section');
  check(m === 23 && new Set(rays).size === m, 'direction count');
  check(rays.every(x => Number.isInteger(x) && x >= 27 && x < order &&
    x === representative(x)), 'ray representation');
  const barred = new Set(inside);
  for (const a of original.slice(0, 3)) {
    for (const b of inside) {
      barred.add(representative(sum(a, b)));
      barred.add(representative(sum(a, negative(b))));
    }
  }
  barred.add(representative(sum(13, B)));
  barred.add(representative(sum(13, negative(B))));
  check(rays.every(x => !barred.has(x)), 'forbidden fixed pencil secant');
  const quotientClasses = new Map();
  for (const [i, v] of rays.entries()) {
    const q = Math.floor(v / 27);
    const key = representative(q);
    if (!quotientClasses.has(key)) quotientClasses.set(key, []);
    quotientClasses.get(key).push([i, q === key ? 1 : -1]);
  }
  const groups = [...quotientClasses.values()];
  check(groups.every(g => g.length <= 2), 'quotient capacity');

  const rows = [];
  const tight = [];
  let low = 1000, high = 1000, equalities = 0;
  for (const f of normals) {
    const w = inside.reduce((s, x, i) => s + (dot(f, x) === 0 ? weights[i] : 0), 0);
    check(w % 3 === 0, 'ternary divisibility');
    const signs = rays.map(x => [0, 1, -1][dot(f, x)]);
    const zeros = signs.filter(x => x === 0).length;
    const lower = Number(f % 27 === 0);
    for (const c of [0, 1, 2]) {
      const h2 = 2 * ((w + (c === 0 ? 12 : 0) - 24) / 3)
        + (c === 0 ? 2 * zeros : m - zeros);
      low = Math.min(low, h2 - 2 * lower);
      high = Math.min(high, 34 - h2);
      check(h2 >= 2 * lower && h2 <= 34, 'infeasible half-weight slice');
      if (h2 === 2 * lower) equalities++;
      if (c === 1 && h2 === 2 * lower) tight.push({f, signs});
    }
    rows.push({w, lower, signs});
  }
  const internal = (weights.reduce((a,b) => a+b, 0) - 24) / 3;
  check(internal === 1 && normals.length === 364, 'hyperplane H');
  const secants = new Set();
  for (const [i,a] of original.entries()) for (const b of original.slice(i+1)) {
    secants.add(representative(sum(a,b)));
    secants.add(representative(sum(a,negative(b))));
  }
  const independent = rankWitness(tight);
  check(independent.length === m, 'tight-slice sign matrix');
  for (let i = 0; i < m; ++i) for (let j = i; j < m; ++j) {
    const v = rows.reduce((s,r) => s + r.signs[i]*r.signs[j], 0);
    check(v === (i === j ? 243 : 0), 'normal Gram matrix');
  }
  const result = {
    second_medium: B, nonzero_quotient_directions: groups.length,
    ambient_hyperplanes: 1 + 3 * normals.length,
    exterior_secant_directions: rays.filter(x => secants.has(x)).length,
    least_double_lower_margin: low, least_double_upper_margin: high,
    exact_lower_cuts_plus_internal_hyperplane: equalities + 1,
    tight_nonzero_slice_normals: tight.length,
    rank_mod_5: independent.length, independent_tight_normals: independent
  };
  if (!exhaustivePhases) return result;
  let cases = 0, passing = 0, minViolations = Infinity, minDeficit = Infinity;
  for (let bits = 0; bits < 2 ** (groups.length-1); bits++) {
    const phase = Array(m).fill(0);
    groups.forEach((g,k) => {
      const base = (bits >> k) & 1 ? -1 : 1;
      g.forEach(([i, local], j) => { phase[i] = base * local * (j ? -1 : 1); });
    });
    let violations = 0, deficit = 0;
    for (const {w, lower, signs} of rows) {
      let plus = 0, minus = 0;
      for (let i = 0; i < m; i++) {
        const s = phase[i] * signs[i];
        if (s > 0) plus++;
        if (s < 0) minus++;
      }
      for (const count of [plus,minus]) {
        const value = w / 3 - 8 + count;
        const excess = Math.max(0, lower - value, value - 17);
        if (excess) { violations++; deficit += excess; }
      }
    }
    cases++;
    if (!violations) passing++;
    if (violations < minViolations || (violations === minViolations && deficit < minDeficit)) {
      minViolations = violations;
      minDeficit = deficit;
    }
  }
  return {...result, sign_cases_up_to_global_negation: cases, sign_cases_passing: passing,
    minimum_failed_hyperplanes: minViolations, total_deficit_at_best: minDeficit};
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const input = JSON.parse(readFileSync(new URL('./half-integral-phase-covers.json', import.meta.url)));
  for (const section of input.sections) {
    const result = checkSection(section);
    for (const [key, value] of Object.entries(result)) {
      check(JSON.stringify(value) === JSON.stringify(section.checks[key]), key);
    }
    console.log(JSON.stringify(result));
  }
}
