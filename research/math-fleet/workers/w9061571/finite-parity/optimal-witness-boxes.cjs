"use strict";

const assert = require("node:assert/strict");

const limit = 1_000_000;
const maxY = 1_980;
const maxZ = 1_413;
const absent = [2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285];
const oneZ = [3,5,480];
const skipped = new Uint8Array(limit + 1);
for (const n of [0,1,...absent,...oneZ]) skipped[n] = 1;

function totients() {
  const phi = Uint32Array.from({ length: maxY + 1 }, (_, n) => n);
  for (let p = 2; p <= maxY; p++) {
    if (phi[p] !== p) continue;
    for (let n = p; n <= maxY; n += p) phi[n] -= phi[n] / p;
  }
  return phi;
}

function tracker(sentinel) {
  const first = new Uint16Array(limit + 1).fill(sentinel);
  const second = new Uint16Array(limit + 1).fill(sentinel);
  const histogram = new Int32Array(sentinel + 1);
  histogram[sentinel] = limit - 1 - absent.length - oneZ.length;
  let worst = sentinel;
  return {
    update(n, value, allowEqual) {
      if (skipped[n]) return;
      const best = first[n];
      let next;
      if (value < best) {
        next = best;
        first[n] = value;
      } else if ((allowEqual || value !== best) && value < second[n]) {
        next = value;
      } else {
        return;
      }
      if (next === second[n]) return;
      histogram[second[n]]--;
      histogram[next]++;
      second[n] = next;
    },
    improved() {
      const previous = worst;
      while (histogram[worst] === 0) worst--;
      if (previous === worst) return null;
      const attaining = [];
      for (let n = 2; n <= limit; n++)
        if (!skipped[n] && second[n] === worst) attaining.push(n);
      return { worst, attaining };
    }
  };
}

function scanByY(phi, maxX = 31) {
  const track = tracker(maxZ + 1);
  const frontier = [];
  const counted = new Uint8Array(limit + 1);
  const pairZ = new Uint16Array(limit + 1);
  const diverse = new Uint8Array(limit + 1);
  let total = 0;
  for (let y = 1; y <= maxY; y++) {
    const weight = y * phi[y];
    for (let x = 0; x <= maxX && x ** 4 + weight < limit; x++) {
      const base = x ** 4 + weight;
      for (let z = 1, n = base + 1; n <= limit; n += ++z) {
        total++;
        if (counted[n] < 2) counted[n]++;
        if (pairZ[n] === 0) pairZ[n] = z;
        else if (pairZ[n] !== z) diverse[n] = 1;
        track.update(n, z, false);
      }
    }
    const improved = track.improved();
    if (improved) frontier.push({ y, z: improved.worst, criticalN: improved.attaining });
  }
  const missingPairs = [], lackingDistinctZ = [];
  for (let n = 2; n <= limit; n++) {
    if (counted[n] < 2) missingPairs.push(n);
    if (counted[n] === 2 && !diverse[n]) lackingDistinctZ.push(n);
  }
  assert.deepEqual(missingPairs,absent);
  assert.deepEqual(lackingDistinctZ,oneZ);
  return { total, frontier, missingPairs, lackingDistinctZ };
}

function scanByZ(phi, maxX = 31) {
  const track = tracker(maxY + 1);
  const lastGroup = new Uint16Array(limit + 1);
  const touched = new Uint32Array(limit + 1);
  const smallestY = new Uint16Array(limit + 1);
  const frontier = [];
  let total = 0;
  for (let z = 1; z <= maxZ; z++) {
    const triangle = z * (z + 1) / 2;
    let used = 0;
    for (let y = 1; y <= maxY; y++) {
      const weight = y * phi[y] + triangle;
      for (let x = 0; x <= maxX && weight + x ** 4 <= limit; x++) {
        total++;
        const n = weight + x ** 4;
        // Ascending y makes the first hit minimal for this particular z and n.
        if (lastGroup[n] === z) continue;
        lastGroup[n] = z;
        smallestY[n] = y;
        touched[used++] = n;
      }
    }
    for (let i = 0; i < used; i++) {
      const n = touched[i];
      // Equal y from two different z groups is allowed.
      track.update(n, smallestY[n], true);
    }
    const improved = track.improved();
    if (improved) frontier.push({ z, y: improved.worst, criticalN: improved.attaining });
  }
  return { total, frontier };
}

function allRepresentations(n, phi) {
  const rows = [];
  for (let y = 1; y <= maxY; y++) {
    for (let x = 0; x ** 4 + y * phi[y] < n; x++) {
      const rem = n - x ** 4 - y * phi[y];
      const discriminant = 1 + 8 * rem;
      const root = Math.floor(Math.sqrt(discriminant));
      if (root * root === discriminant && root % 2 === 1) rows.push([x,y,(root - 1) / 2]);
    }
  }
  return rows;
}

function main() {
  const phi = totients();
  const byY = scanByY(phi);
  const byZ = scanByZ(phi);
  assert.equal(byY.total,39_057_703);
  assert.equal(byY.total,byZ.total);
  const pairs = byY.frontier.map(p => [p.y,p.z]);
  assert.deepEqual(pairs,byZ.frontier.map(p => [p.y,p.z]).reverse());
  const challenging = [...new Set([...byY.frontier,...byZ.frontier].flatMap(p => p.criticalN))].sort((a,b)=>a-b);
  const witnesses = Object.fromEntries(challenging.map(n => [n,allRepresentations(n,phi)]));
  const special = Object.fromEntries([...absent,...oneZ].map(n => [n,allRepresentations(n,phi)]));
  for (const n of absent) assert.equal(special[n].length,1);
  for (const n of oneZ) {
    assert(special[n].length >= 2);
    assert.equal(new Set(special[n].map(t => t[2])).size,1);
    assert(special[n].every(t => t[1] <= 827 && t[2] <= 832));
  }
  return { limit, maxY, maxZ, byY, byZ, witnesses, special };
}
if (require.main === module) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports = Object.assign(main, { totients, scanByY, scanByZ });
