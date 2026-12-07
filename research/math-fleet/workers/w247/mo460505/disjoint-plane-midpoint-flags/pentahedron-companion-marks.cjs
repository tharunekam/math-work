'use strict';
const assert = require('node:assert/strict');
const {models} = require('./pasch-cone-fillings.cjs');
const {markedPlaneTables, satMatch} = require('./seven-direction-star.cjs');
function profile(source, pairs) {
  const domain = new Set(pairs.map(([x]) => x).filter(x => x >= 3));
  const stars = [...domain].filter(x => [0, 1, 2].every(p => domain.has(source.t[x][p])));
  const lines = [];
  for (const x of domain) for (const y of domain) if (x < y) {
    const z = source.t[x][y];
    if (z > y && domain.has(z)) lines.push([x, y, z]);
  }
  if (stars.length === 3 && domain.size !== 10) {
    const colors = new Set();
    for (const x of stars) for (const y of stars) if (x < y) colors.add(source.t[x][y]);
    assert.deepEqual([...colors].sort(), [0, 1, 2]);
    assert.equal(lines.length, 1);
    assert.ok(lines[0].every(x => !stars.includes(x)));
  }
  return [domain.size, stars.length, lines.length].join("/");
}
function anchoredSpectra(A, B) {
  const anchor = Array.from({length: 7}, (_, i) => [i, i]);
  const queue = [], seen = new Set(), signatures = new Set();
  function accept(pairs) {
    const result = satMatch(A, B, pairs, false);
    if (!result.ok) return;
    const k = result.switched;
    if (k > 6 && k !== 10) return;
    const image = new Int8Array(13).fill(-1);
    for (const [u, v] of result.map) image[u] = v;
    const key = [...image.subarray(7)].join(",");
    if (seen.has(key)) return;
    seen.add(key);
    signatures.add(profile(A, result.map));
    if (k < 6) queue.push([result.map, image, new Set(result.map.map(pair => pair[1]))]);
  }
  accept(anchor);
  for (let n = 0; n < queue.length; ++n) {
    const [pairs, image, used] = queue[n];
    for (let x = 7; x < 13; ++x) if (image[x] < 0) {
      for (let y = 7; y < 13; ++y) if (!used.has(y)) accept([...pairs, [x, y]]);
    }
  }
  // The first four named points generate the plane. Equal canonical tables
  // are exactly the full isomorphisms respecting the fixed labels.
  if (A === B) signatures.add("10/10/10");
  return signatures;
}
function starCensus(models) {
  const families = models.map((m, type) => markedPlaneTables(m).map(A => {
    const mark = A.mark < 0 && A.t[4][5] === 6 ? 3 : A.mark;
    return {type, mark, t: A.t};
  }));
  const all = families.flat(), summary = {}, selfBlank = [0, 0];
  const anchor = Array.from({length: 7}, (_, i) => [i, i]);
  for (const [i, A] of all.entries()) {
    if (A.mark === -1) {
      const closure = satMatch(A, A, anchor, false);
      assert.ok(closure.ok && closure.switched === 10);
      ++selfBlank[A.type];
    }
    for (let j = i; j < all.length; ++j) {
      const B = all[j];
      if (A.mark !== B.mark) continue;
      const group = ["cyclic/cyclic", "cyclic/noncyclic", "noncyclic/noncyclic"][A.type + B.type];
      const out = summary[group] ??= {tablePairs: 0, admitted: {}};
      ++out.tablePairs;
      for (const v of anchoredSpectra(A, B)) out.admitted[v] = (out.admitted[v] || 0) + 1;
    }
  }
  assert.deepEqual(selfBlank, [16, 144]);
  return {selfBlank, summary};
}
function diagonalGeometry(model) {
  let diagonalsChecked = 0;
  for (const pasch of model.pasches) {
    const vertices = [...new Set(pasch.flat())], diagonal = [];
    for (const x of vertices) for (const y of vertices) if (x < y) {
      if (!pasch.some(l => l.includes(x) && l.includes(y))) diagonal.push(model.op[x][y]);
    }
    assert.equal(new Set(diagonal).size, 3);
    assert.equal(model.op[diagonal[0]][diagonal[1]], diagonal[2]);
    ++diagonalsChecked;
  }
  const blankProfiles = {};
  for (const l of model.lines) {
    const p = model.pasches.filter(h => h.includes(l)).length;
    let m = 0;
    for (let x = 0; x < 13; ++x) if (!l.includes(x)) {
      const y = l.map(a => model.op[a][x]);
      if (model.op[y[0]][y[1]] === y[2]) ++m;
    }
    const key = [p, m, 10 - 3*p - m].join("/");
    blankProfiles[key] = (blankProfiles[key] || 0) + 1;
  }
  return {diagonalsChecked, blankProfiles};
}
function petersenDirections() {
  const edges = [];
  for (let i = 0; i < 5; ++i) for (let j = i+1; j < 5; ++j) edges.push([i, j]);
  const neighbors = edges.map(([i, j]) => edges.map((e, k) => e.includes(i) || e.includes(j) ? -1 : k).filter(k => k >= 0));
  const selected = Array(10).fill(-1), indegree = new Uint8Array(10);
  const byArrowCountAndTripleTargets = {}, permutations = {};
  function visit(x) {
    if (x < 10) {
      visit(x+1);
      for (const y of neighbors[x]) {
        ++indegree[y]; selected[x] = y; visit(x+1); selected[x] = -1; --indegree[y];
      }
      return;
    }
    if (indegree.includes(2)) return;
    const arrows = selected.filter(y => y >= 0).length;
    const high = [...indegree].flatMap((m, i) => m === 3 ? [i] : []);
    assert.ok(high.length <= 2);
    if (high.length === 2) assert.ok(neighbors[high[0]].includes(high[1]));
    const key = [arrows, high.length].join("/");
    byArrowCountAndTripleTargets[key] = (byArrowCountAndTripleTargets[key] || 0) + 1;
    if (arrows === 10 && !high.length) {
      const sizes = [], seen = new Set();
      for (let start=0; start < 10; ++start) if (!seen.has(start)) {
        let v = start, n = 0;
        while (!seen.has(v)) {seen.add(v); v=selected[v]; ++n;}
        sizes.push(n);
      }
      const parts = sizes.sort((a,b) => a-b).join("+");
      permutations[parts] = (permutations[parts] || 0) + 1;
    }
  }
  visit(0);
  return {byArrowCountAndTripleTargets, permutations};
}
console.log(JSON.stringify({
  stars: starCensus(models),
  planes: models.map(diagonalGeometry),
  marks: petersenDirections()
}, null, 2));
