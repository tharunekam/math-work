"use strict";

// Exhaustive checker for the B3+ matching theorem. Node.js, no packages.
function isB3Plus(a) {
  const sums = new Map();
  for (let i = 0; i < a.length; i++)
    for (let j = i; j < a.length; j++)
      for (let k = j; k < a.length; k++) {
        const value = a[i] + a[j] + a[k];
        const row = [a[i], a[j], a[k]];
        const previous = sums.get(value) || [];
        if (previous.some(p => p.every(x => !row.includes(x)))) return false;
        previous.push(row);
        sums.set(value, previous);
      }
  return true;
}
function isB3(a) {
  const sums = new Set();
  for (let i = 0; i < a.length; i++)
    for (let j = i; j < a.length; j++)
      for (let k = j; k < a.length; k++) {
        const s = a[i] + a[j] + a[k];
        if (sums.has(s)) return false;
        sums.add(s);
      }
  return true;
}
function check(a) {
  const sums = new Map();
  for (let i = 0; i < a.length; i++)
    for (let j = i; j < a.length; j++) {
      const s = a[i] + a[j];
      if (!sums.has(s)) sums.set(s, []);
      sums.get(s).push([a[i], a[j]]);
    }
  const relations = [];
  const special = [];
  for (const pairs of sums.values()) {
    for (let i = 0; i < pairs.length; i++)
      for (let j = 0; j < i; j++) relations.push([...new Set([...pairs[i], ...pairs[j]])]);
    if (pairs.length >= 3 || (pairs.length > 1 && pairs.some(([x,y]) => x === y)))
      special.push(pairs);
  }
  const used = new Set(), matching = [];
  function component(vertices, pairs) {
    for (const x of vertices) {
      if (used.has(x)) throw Error("overlapping components");
      used.add(x);
    }
    const V = new Set(vertices);
    for (const edge of relations)
      if (edge.some(x => V.has(x)) && !edge.every(x => V.has(x)))
        throw Error("cross-component pair identity");
    matching.push(...pairs.filter(([x,y]) => x !== y));
  }
  for (const pairs of special) component([...new Set(pairs.flat())], pairs);
  const free = a.filter(x => !used.has(x));
  const gaps = new Map();
  for (let i = 0; i < free.length; i++)
    for (let j = 0; j < i; j++) {
      const d = free[i] - free[j];
      if (!gaps.has(d)) gaps.set(d, []);
      gaps.get(d).push([free[j],free[i]]);
    }
  for (const pairs of gaps.values()) if (pairs.length >= 3)
    component(pairs.flat(), pairs);
  for (const edge of relations) if (!edge.some(x => used.has(x))) {
    if (edge.length !== 4) throw Error("unexpected residual diagonal");
    component(edge, [[edge[0],edge[1]]]);
  }
  for (const e of relations)
    if (!matching.some(([x,y]) => e.includes(x) && e.includes(y)))
      throw Error("uncovered relation");
  const neighbors = new Map(a.map(x => [x,[]]));
  function edge(x,y) {
    neighbors.get(x).push(y);
    neighbors.get(y).push(x);
  }
  for (const [x,y] of matching) edge(x,y);
  for (let i = 1; i < a.length; i += 2) edge(a[i-1],a[i]);
  const color = new Map();
  for (const x of a) if (!color.has(x)) {
    const q = [x];
    color.set(x, false);
    while (q.length) {
      const u = q.pop();
      for (const v of neighbors.get(u)) {
        if (color.has(v)) {
          if (color.get(v) === color.get(u)) throw Error("odd cycle");
        } else {
          color.set(v,!color.get(u));
          q.push(v);
        }
      }
    }
  }
  if (!isB3(a.filter(x => color.get(x))) || !isB3(a.filter(x => !color.get(x))))
    throw Error("nonunique triples in a color");
  let imbalance = 0;
  for (const x of a) {
    imbalance += color.get(x) ? 1 : -1;
    if (Math.abs(imbalance) > 1) throw Error("unbalanced prefix");
  }
}
function run(N) {
  let good = 0, largest = 0, extensions = 0;
  function walk(a,next) {
    check(a);
    good++;
    largest = Math.max(largest, a.length);
    for (let x = next; x < N; x++) {
      const b = [...a,x];
      extensions++;
      if (isB3Plus(b)) walk(b,x+1);
    }
  }
  walk([],0);
  return {intervalSize:N, subsets:2**N, b3Plus:good, largest, extensions};
}
const limit = typeof process === "undefined" ? 20 : Number(process.argv[2] || 20);
const result = run(limit);
const twins = [];
for (let i = 0; i < 12; i++) twins.push(10**i * 5, 10**i * 5 + 1);
if (!isB3Plus(twins)) throw Error("two-sheet test input");
check(twins);
const symmetric = [-10000,-1000,-100,-10,0,10,100,1000,10000];
if (!isB3Plus(symmetric)) throw Error("symmetric test input");
check(symmetric);
if (typeof console !== "undefined") console.log(JSON.stringify(result));
