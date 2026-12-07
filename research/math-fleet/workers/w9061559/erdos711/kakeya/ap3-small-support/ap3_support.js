"use strict";
// Exact extremal counts of distinct positive differences of three-term APs.
// Run with Node.js 18 or newer: node ap3_support.js
// Every geometric operation uses checked, exactly represented integers.

const assert = (condition, message) => {
  if (!condition) throw new Error(message);
};

function checked(x) {
  assert(Number.isSafeInteger(x), "arithmetic exceeded exact integer range");
  return x;
}
const plus = (a, b) => checked(a + b);
const minus = (a, b) => checked(a - b);
const times = (a, b) => checked(a * b);
function quotient(a, b) {
  assert(b !== 0 && a % b === 0, "nonintegral quotient");
  return checked(a / b);
}
function gcd(a, b) {
  a = Math.abs(a);
  b = Math.abs(b);
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}
function cumulative(gaps) {
  const positions = [0];
  for (const gap of gaps) positions.push(plus(positions.at(-1), gap));
  return positions;
}
function primitiveRay(vector) {
  const divisor = vector.reduce(gcd, 0);
  assert(divisor > 0 && vector.every(x => x >= 0), "invalid nonnegative ray");
  let support = 0;
  vector.forEach((x, i) => { if (x !== 0) support |= 1 << i; });
  return {support, vector: vector.map(x => quotient(x, divisor))};
}
function orderedTriples(n) {
  const triples = [];
  for (let i = 0; i < n; ++i)
    for (let j = i + 1; j < n; ++j)
      for (let k = j + 1; k < n; ++k) triples.push([i, j, k]);
  return triples;
}
const midpointEquation = (points, i, j, k) =>
  minus(minus(times(2, points[j]), points[i]), points[k]);

// Intersect a nonnegative subspace cone with one more linear equation.
// A minimal feasible support determines a unique primitive extreme ray.
function intersect(rays, values) {
  const positive = [];
  const negative = [];
  const candidates = new Map();
  values.forEach((v, i) => {
    if (v > 0) positive.push(i);
    else if (v < 0) negative.push(i);
    else candidates.set(rays[i].support, rays[i]);
  });
  for (const i of positive) for (const j of negative) {
    const support = rays[i].support | rays[j].support;
    if (candidates.has(support)) continue;
    const divisor = gcd(values[i], values[j]);
    const a = quotient(-values[j], divisor), b = quotient(values[i], divisor);
    const vector = rays[i].vector.map((x, k) =>
      plus(times(a, x), times(b, rays[j].vector[k])));
    candidates.set(support, primitiveRay(vector));
  }
  const all = [...candidates.values()];
  return all.filter(r => !all.some(t =>
    t.support !== r.support && (t.support & r.support) === t.support
  )).sort((a, b) => a.support - b.support);
}

function classify(n, minimumSavedScore) {
  assert(Number.isInteger(n) && n >= 3 && n <= 8, "supported range is 3..8");
  const dimension = n - 1, fullSupport = (1 << dimension) - 1;
  const initial = Array.from({length: dimension}, (_, j) =>
    primitiveRay(Array.from({length: dimension}, (_, i) => Number(i === j))));
  const triples = orderedTriples(n), levels = [], histogram = Array(triples.length + 1).fill(0);
  const saved = [];
  let layer = [initial], transitions = 0;
  while (layer.length) {
    const rank = levels.length, next = new Map();
    levels.push(layer.length);
    for (const rays of layer) {
      const positions = rays.map(r => cumulative(r.vector));
      const differences = new Set();
      for (const [i, j, k] of triples) {
        const values = positions.map(x => midpointEquation(x, i, j, k));
        if (values.every(v => v === 0)) {
          differences.add(positions.map(x => minus(x[j], x[i])).join(","));
        } else if (values.some(v => v > 0) && values.some(v => v < 0)) {
          ++transitions;
          const newRays = intersect(rays, values);
          assert(newRays.reduce((s, r) => s | r.support, 0) === fullSupport,
            "intersection lacks a strictly positive gap vector");
          const key = newRays.map(r => r.vector.join(",")).join(";");
          if (!next.has(key)) next.set(key, newRays);
        }
      }
      const score = differences.size;
      ++histogram[score];
      if (score >= minimumSavedScore)
        saved.push({rank, score, rays: rays.map(r => r.vector)});
    }
    layer = [...next.values()];
  }
  while (histogram.at(-1) === 0) histogram.pop();
  return {n, maximum: histogram.length - 1, levels, histogram, transitions, saved};
}

function positiveDifferences(positions) {
  const present = new Set(positions), steps = new Set();
  for (const a of positions) for (const b of positions)
    if (a < b && present.has(minus(times(2, b), a))) steps.add(minus(b, a));
  return [...steps].sort((a, b) => a - b);
}
function normalizePositions(sorted) {
  const gapsFromOrigin = sorted.map(x => minus(x, sorted[0]));
  const divisor = gapsFromOrigin.reduce(gcd, 0);
  return gapsFromOrigin.map(x => quotient(x, divisor));
}
// A new direction needs two old sites. Doubling the old coordinates makes
// every midpoint integral; we allow new sites on either side of the old set.
function extensions(positions) {
  const old = positions.map(x => times(2, x)), present = new Set(old), extra = new Set();
  for (const a of old) for (const b of old) if (a !== b) {
    extra.add(minus(times(2, a), b));
    extra.add(quotient(plus(a, b), 2));
  }
  const result = [];
  for (const z of extra) if (!present.has(z)) {
    const points = [...old, z].sort((a, b) => a - b);
    result.push({points: normalizePositions(points), score: positiveDifferences(points).length});
  }
  return result;
}

// For two-ray eight-site shapes, every doubled possible new site is a
// linear form in the two nonnegative coefficients. Record all changes in
// the set of APs, then sample one point free of every accidental equality.
function twoRayRatios(first, second) {
  const forms = new Map(), walls = new Map();
  function wall(a, b) {
    if (a === 0 || b === 0 || Math.sign(a) === Math.sign(b)) return;
    const d = gcd(a, b);
    const pair = [quotient(Math.abs(b), d), quotient(Math.abs(a), d)];
    walls.set(pair.join(","), pair);
  }
  for (const [i, j, k] of orderedTriples(first.length))
    wall(midpointEquation(first, i, j, k), midpointEquation(second, i, j, k));
  for (let i = 0; i < first.length; ++i) for (let j = 0; j < first.length; ++j) if (i !== j) {
    const mid = [plus(first[i], first[j]), plus(second[i], second[j])];
    const end = [minus(times(4, first[i]), times(2, first[j])),
      minus(times(4, second[i]), times(2, second[j]))];
    forms.set(mid.join(","), mid);
    forms.set(end.join(","), end);
  }
  const list = [...forms.values()];
  for (let i = 0; i < list.length; ++i) for (let j = 0; j < i; ++j)
    wall(minus(list[i][0], list[j][0]), minus(list[i][1], list[j][1]));
  const generic = [1, plus(1, times(32, Math.max(...first, ...second)))];
  return {walls: [...walls.values()], generic};
}

function record(hist, score) { hist[score] = (hist[score] || 0) + 1; }
function extensionCensus(sets, wanted) {
  const hist = {}, accepted = new Map();
  for (const points of sets) for (const ext of extensions(points)) {
    record(hist, ext.score);
    if (ext.score >= wanted) accepted.set(ext.points.join(","), ext.points);
  }
  return {hist, shapes: [...accepted.values()].sort((a, b) =>
    a.join(",").localeCompare(b.join(","), "en"))};
}
function transfer(eight) {
  const maxEight = eight.saved.filter(f => f.score === 8);
  assert(maxEight.every(f => f.rays.length === 1), "n=8 maximum has free ratios");
  const directNine = extensionCensus(maxEight.map(f => cumulative(f.rays[0])), 10);
  const nine = new Map();
  const near = {oneRay: 0, twoRay: 0, exceptionalRatios: 0, extensions: 0,
    acceptedWithMultiplicity: 0, genericTen: 0};
  function inspect(points, generic = false) {
    for (const ext of extensions(points)) {
      ++near.extensions;
      assert(ext.score <= 10, "n=9 lower/upper certificates disagree");
      if (ext.score === 10) {
        ++near.acceptedWithMultiplicity;
        if (generic) ++near.genericTen;
        nine.set(ext.points.join(","), ext.points);
      }
    }
  }
  for (const f of eight.saved) {
    if (f.rays.length === 1) { ++near.oneRay; inspect(cumulative(f.rays[0])); continue; }
    assert(f.rays.length === 2 && f.rank === 5, "unexpected high-score dimension");
    ++near.twoRay;
    const [first, second] = f.rays.map(cumulative);
    const {walls, generic} = twoRayRatios(first, second);
    function evaluate([u, v]) {
      return first.map((x, i) => plus(times(u, x), times(v, second[i])));
    }
    near.exceptionalRatios += walls.length;
    for (const pair of walls) inspect(evaluate(pair));
    inspect(evaluate(generic), true);
  }
  assert(near.genericTen === 0, "positive-dimensional maximum requires a different transfer");
  const ten = extensionCensus([...nine.values()], 13);
  const eleven = extensionCensus(ten.shapes, 16);
  return {directNineExtensions: directNine.hist, near,
    primitiveNineMaximizers: [...nine.values()].sort((a,b) =>
      a.join(",").localeCompare(b.join(","),"en")),
    tenExtensions: ten.hist, primitiveTenMaximizers: ten.shapes,
    elevenExtensionsOfMaximalTen: eleven.hist};
}


// For a genuine multiple row the start of a triple of step d must
// coincide with -offset modulo d. Pairwise gcd compatibility is the
// generalized Chinese remainder criterion for the selected congruences.
function testDivisibleNine(shapes) {
  function analyze(points) {
    const sites=new Set(points);
    const rows=positiveDifferences(points).map(step => ({
      step, starts:points.filter(x => sites.has(plus(x,step)) &&
        sites.has(plus(x,times(2,step))))
    }));
    const choices=[];
    function consistent(i) {
      if (i===rows.length) return true;
      const row=rows[i];
      for (const start of row.starts) {
        if (choices.some(([d,a]) => minus(start,a)%gcd(d,row.step)!==0)) continue;
        choices.push([row.step,start]);
        if (consistent(i+1)) return true;
        choices.pop();
      }
      return false;
    }
    let incompatiblePair=null;
    for (let i=0;i<rows.length && !incompatiblePair;++i)
      for (let j=i+1;j<rows.length && !incompatiblePair;++j) {
        const a=rows[i], b=rows[j], divisor=gcd(a.step,b.step);
        const residues=row=>[...new Set(row.starts.map(x=>x%divisor))].sort((x,y)=>x-y);
        const left=residues(a), right=residues(b);
        if (left.every(x=>!right.includes(x)))
          incompatiblePair={steps:[a.step,b.step], gcd:divisor, startResidues:[left,right]};
      }
    return {least:rows[0].step, greatest:rows.at(-1).step,
      commonOffset:consistent(0), incompatiblePair};
  }
  const records=shapes.map(analyze);
  const best=records.reduce((a,b) => times(b.least,a.greatest)>times(a.least,b.greatest) ? b : a);
  const divisor=gcd(best.least,best.greatest);
  return {shapes:records.length, compatible:records.filter(r=>r.commonOffset).length,
    largestMinMaxRatio:[quotient(best.least,divisor),quotient(best.greatest,divisor)], records};
}

function main() {
  const seven = classify(7, 100), eight = classify(8, 7);
  const extensionsResult = transfer(eight);
  const examples = [
    [0,1,2,4,7,8,14],
    [0,2,4,8,14,15,16,28],
    [0,2,4,8,9,14,15,16,28],
    [0,12,17,20,22,23,24,28,34,44],
    [0,10,16,20,21,22,24,27,32,44,64]
  ].map(points => ({points, steps: positiveDifferences(points)}));
  const {saved: save7, ...s7} = seven, {saved: save8, ...s8} = eight;
  return {seven: s7, eight:s8, extension:extensionsResult, examples,
    commonDivisibility:testDivisibleNine(extensionsResult.primitiveNineMaximizers)};
}

module.exports = {assert,plus,minus,times,quotient,gcd,cumulative,classify,positiveDifferences};
if (require.main === module) process.stdout.write(JSON.stringify(main(), null, 2) + "\n");
