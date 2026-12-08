// node three-triples.mjs WORKER_ROOT SUPPORT_PROFILES_DIRECTORY
import fs from 'node:fs';
import path from 'node:path';
import {
  pathToFileURL
} from 'node:url';
const [root, support] = process.argv.slice(2);
const {
  strip,
  pairs
} = await import(pathToFileURL(path.resolve(support, 'signed-transfer.mjs')));
const triples = JSON.parse(fs.readFileSync(path.resolve(root, 'nine/triple-classification.json'), 'utf8')).triples;
const transpose = a => a.map(([x, y]) => [y, x]);
const same = (a, b) => a.size === b.size && [...a].every(v => b.has(v));

function intersect(a, b) {
  for (const v of a)
    if (b.has(v)) return true;
  return false
}

function colour(n, points) {
  let a = [0, 0, 0],
    b = [0, 0, 0];
  for (const [x, y] of points) {
    a[y % 3] += x % 2 ? -1 : 1;
    b[x % 3] += y % 2 ? -1 : 1
  }
  return [a[0] - a[2], a[1] - a[2], b[0] - b[2], b[1] - b[2], a[2], b[2]]
}
const fmt = v => v.map((x, k) => k < 4 ? x : ((x % 2) + 2) % 2).join(',');
const plus = (x, y) => x.map((v, k) => v + y[k]);
const minus = (x, y) => x.map((v, k) => v - y[k]);
const reflect = (n, k, pts) => pts.map(([r, c]) => [k & 2 ? n - 1 - r : r, k & 1 ? n - 1 - c : c]);

function wanted(n, h) {
  let c = [0, 1, 2].map(r => n % 2 * Math.floor((n + 2 - r) / 3));
  return [c[0] - c[2], c[1] - c[2], c[0] - c[2], c[1] - c[2], c[2] - (n * n - h) / 5, c[2] - (n * n - h) / 5]
}

function cleanComparator(depth, n) {
  const z = strip(depth),
    left = new Map(),
    right = new Map(),
    cache = new Map();
  let unstable = 0;

  function name(points, axis) {
    const p = axis ? transpose(points) : points.slice();
    return JSON.stringify(p.filter(q => q[1] < depth).sort((a, b) => a[0] - b[0] || a[1] - b[1]));
  }

  function fromLeft(a) {
    if (!left.has(a)) {
      let current = z.prefix(JSON.parse(a), 15);
      for (let k = 15; k < n - 17; k++) current = z.next(current, 0);
      let future = current;
      for (let k = 0; k < 6; k++) future = z.next(future, 0);
      if (!same(current, future)) unstable++;
      left.set(a, current);
    }
    return left.get(a);
  }

  function join(p, q, axis) {
    let a = name(p, axis),
      b = name(q, axis);
    if (a > b)[a, b] = [b, a];
    const key = a + ';' + b;
    if (!cache.has(key)) {
      if (!right.has(b)) right.set(b, z.partners(z.prefix(JSON.parse(b), 15)));
      cache.set(key, intersect(fromLeft(a), right.get(b)));
    }
    return cache.get(key);
  }
  return {
    join,
    stats: () => ({
      left: left.size,
      right: right.size,
      edges: cache.size,
      unstable
    })
  };
}

function threeTriples(n, triples, pairs, depth) {
  const count = triples.length,
    points = triples.concat(pairs),
    z = strip(depth),
    seen = new Map(),
    proj = [],
    names = points.map(p => [p, transpose(p)].map(list => {
      const q = list.filter(v => v[1] < depth).sort((a, b) => a[0] - b[0] || a[1] - b[1]),
        k = JSON.stringify(q);
      if (!seen.has(k)) {
        seen.set(k, proj.length);
        proj.push(q)
      }
      return seen.get(k)
    }));
  const left = proj.map(q => {
    let a = z.prefix(q, 15);
    for (let j = 15; j < n - 17; j++) a = z.next(a, 0);
    let b = a;
    for (let j = 0; j < 6; j++) b = z.next(b, 0);
    if (a.size !== b.size || [...a].some(x => !b.has(x))) throw Error('period');
    return a
  });
  const right = proj.map(q => z.partners(z.prefix(q, 15)));
  const flags = left.map(a => right.map(b => {
    for (const v of a)
      if (b.has(v)) return true;
    return false
  }));
  const join = (a, b, k) => flags[names[a][k]][names[b][k]];
  const signed = Array.from({
    length: 4
  }, (_, i) => points.map(p => colour(n, reflect(n, i, p))));
  const list = [];
  let before = 0;
  for (let se = 0; se < 4; se++) {
    const need = minus(wanted(n, 11), signed[3][count + se]);
    const ne = [],
      sw = [];
    for (let i = 0; i < count; i++) {
      if (join(i, count + se, 0)) ne.push(i);
      if (join(i, count + se, 1)) sw.push(i)
    }
    for (let nw = 0; nw < count; nw++) {
      const wantedPair = minus(need, signed[0][nw]),
        m = new Map();
      for (const s of sw)
        if (join(nw, s, 0)) {
          const key = fmt(signed[2][s]);
          if (!m.has(key)) m.set(key, []);
          m.get(key).push(s)
        }
      for (const e of ne)
        if (join(nw, e, 1)) {
          const vals = m.get(fmt(minus(wantedPair, signed[1][e])));
          if (vals)
            for (const s of vals) {
              before++;
              list.push([nw, e, s, se])
            }
        }
    }
  }
  return {
    n,
    depth,
    before,
    projections: proj.length,
    rows: list
  }
}
const output = [];
for (const n of [84, 79, 74, 69, 76, 71]) {
  let r = threeTriples(n, triples, pairs, 5);
  const ledger = [{
    depth: 5,
    count: r.rows.length
  }];
  for (const depth of [7, 9, 11, 13, 15]) {
    const t = cleanComparator(depth, n);
    r.rows = r.rows.filter(([a, b, c, i]) => t.join(triples[b], pairs[i], 0) &&
      t.join(triples[c], pairs[i], 1) && t.join(triples[a], triples[b], 1) && t.join(triples[a], triples[c], 0));
    const stats = t.stats();
    if (stats.unstable) throw Error('unproved period');
    ledger.push({
      depth,
      count: r.rows.length,
      stats
    });
  }
  if (r.rows.length) throw Error('unresolved triple');
  output.push({
    n,
    ledger
  });
}
console.log(JSON.stringify(output));
