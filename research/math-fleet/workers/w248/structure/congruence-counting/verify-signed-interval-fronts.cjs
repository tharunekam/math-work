'use strict';

const fs = require('node:fs');

function bezout(a, b) {
  if (b === 0) return [a, 1, 0];
  const [g, x, y] = bezout(b, a % b);
  return [g, y, x - Math.floor(a / b) * y];
}

// Write each physical matrix as T^phase times a section over a signed primitive row.
// Right multiplication commutes with the left T action, so each edge has one voltage.
function signedDistances(n) {
  const mod = x => ((x % n) + n) % n;
  const index = new Int32Array(n * n).fill(-1);
  const sections = [];
  for (let c = 0; c < n; c++) {
    for (let d = 0; d < n; d++) {
      const [g, x, y] = bezout(c, d);
      const [h, z] = bezout(g, n);
      if (h !== 1) continue;
      const a = mod(y * z), b = mod(-x * z);
      if (mod(a * d - b * c) !== 1) throw Error('invalid section');
      index[c * n + d] = sections.length;
      sections.push([a, b, c, d]);
    }
  }
  function locate(a, b, c, d) {
    const row = index[mod(c) * n + mod(d)];
    const [x, y] = sections[row];
    return [row, mod(x * b - y * a)];
  }
  const edges = sections.map(([a, b, c, d]) => [
    [b, -a, d, -c], [-b, a, -d, c], [a, a + b, c, c + d], [a, b - a, c, d - c]
  ].map(v => locate(...v)));
  const size = sections.length * n, queue = new Uint32Array(size);
  const depth = new Int16Array(size).fill(-1);
  const [row, phase] = locate(1, 0, 0, 1);
  queue[0] = row * n + phase;
  depth[queue[0]] = 0;
  let end = 1, diameter = 0;
  for (let read = 0; read < end; read++) {
    const id = queue[read], t = id % n, next = depth[id] + 1;
    for (const [target, shift] of edges[Math.floor(id / n)]) {
      const neighbor = n * target + ((t + shift) % n);
      if (depth[neighbor] >= 0) continue;
      depth[neighbor] = next;
      queue[end++] = neighbor;
      diameter = Math.max(diameter, next);
    }
  }
  if (end !== size) throw Error('incomplete physical group');
  return {depth, diameter};
}

function fronts(n, expected) {
  const {depth, diameter} = signedDistances(n);
  const zero = () => Array(diameter + 1).fill(0);
  const sphere = zero(), dilationOne = zero(), dilationTwo = zero();
  const births = zero(), runs = zero(), covered = zero(), blocked = zero(), doubleHits = zero();
  for (let start = 0; start < depth.length; start += n) {
    const at = t => depth[start + ((t % n + n) % n)];
    const birth = t => at(t) <= Math.min(at(t - 1), at(t + 1));
    for (let t = 0; t < n; t++) {
      const j = at(t), first = Math.min(j, at(t - 1), at(t + 1));
      sphere[j]++;
      dilationOne[first]++;
      dilationTwo[Math.min(first, at(t - 2), at(t + 2))]++;
      const neighborRank = at(t - 1);
      if (birth(t - 1) && birth(t + 1) && neighborRank === at(t + 1) &&
          (j !== neighborRank || !birth(t))) doubleHits[neighborRank]++;
      if (!birth(t)) continue;
      births[j]++;
      if (Math.min(at(t - 2), at(t + 2)) < j) covered[j]++;
      if (!birth(t - 1) || at(t - 1) !== j) runs[j]++;
      for (const sign of [-1, 1]) {
        if (birth(t + sign) && at(t + sign) === j) continue;
        if (Math.min(at(t + 2 * sign), at(t + 3 * sign)) < j) blocked[j]++;
      }
    }
  }
  const loss = zero(), endCount = zero(), prediction = [1, 4];
  let old = 0, one = 0, two = 0;
  for (let j = 0; j <= diameter; j++) {
    old += sphere[j]; one += dilationOne[j]; two += dilationTwo[j];
    loss[j] = 2 * one - old - two;
    endCount[j] = 2 * runs[j] - blocked[j];
    if (loss[j] < 0 || endCount[j] < 2 * doubleHits[j]) throw Error('incidence counts');
  }
  const peak = sphere.indexOf(Math.max(...sphere)), uncertainBefore = [], uncertainAfter = [];
  for (let j = 1; j < diameter; j++) {
    const base = births[j + 1] - births[j] - loss[j - 1] - covered[j];
    const change = base + endCount[j] - doubleHits[j];
    if (j >= 2 && births[j] + births[j + 1] > sphere[j]) throw Error('signed birth budget');
    prediction.push(prediction[j] + change);
    if (j < peak && base + Math.ceil(endCount[j] / 2) < 0) uncertainBefore.push(j);
    if (j >= peak && base + endCount[j] > 0) uncertainAfter.push(j);
  }
  if (JSON.stringify(prediction) !== JSON.stringify(sphere) ||
      JSON.stringify(sphere) !== JSON.stringify(expected)) throw Error('signed polynomial at ' + n);
  return {n, size:depth.length, diameter, peak, births, runs, covered, loss, blocked,
          doubleHits, uncertainBefore, uncertainAfter};
}

const csv = fs.readFileSync(process.argv[2], 'utf8').trim().split(/\r?\n/).slice(1);
const archive = new Map(csv.map(line => {
  const [n, ...rank] = line.split(',').map(Number);
  return [n, rank];
}));
const results = [];
for (let n = 3; n <= 99; n++) results.push(fronts(n, archive.get(n)));
console.log(JSON.stringify(results));
