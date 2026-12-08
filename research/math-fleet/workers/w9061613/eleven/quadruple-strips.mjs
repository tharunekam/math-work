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

function quadCandidates(n, quads, triples, pairs) {
  const z = cleanComparator(5, n),
    width = n % 6,
    ord = width === 0 ? [8, 0, 0, 1] : width === 4 ? [4, 0, 1, 0] : [0, 0, 0, 0];
  const signatures = Array.from({
    length: 4
  }, (_, k) => pairs.map(t => colour(n, reflect(n, k, t))));
  const byTrip = Array.from({
    length: 4
  }, (_, k) => {
    const m = new Map();
    for (let i = 0; i < triples.length; i++) {
      const key = fmt(colour(n, reflect(n, k, triples[i])));
      if (!m.has(key)) m.set(key, []);
      m.get(key).push(i)
    }
    return m
  });
  const residual = new Map();
  for (let x = 0; x < 6; x++)
    for (let y = 0; y < 6; y++) {
      const key = fmt(colour(n, [
        [x, y]
      ]));
      if (!residual.has(key)) residual.set(key, []);
      residual.get(key).push(x * 6 + y)
    }
  const target = wanted(n, 11),
    one = [],
    diag = [],
    adj = [];
  for (let q = 0; q < quads.length; q++) {
    const p = quads[q],
      need = minus(target, colour(n, p));
    const side = Array.from({
      length: 2
    }, (_, axis) => pairs.map(pt => z.join(p, pt, axis)));
    for (let a = 0; a < 4; a++)
      for (let b = 0; b < 4; b++) {
        // Diagonal NW quadruple, SE triple, NE/SW double.
        if (side[1][a] && side[0][b]) {
          const needSE = minus(minus(need, signatures[1][a]), signatures[2][b]);
          for (const t of byTrip[3].get(fmt(needSE)) || [])
            if (z.join(pairs[a], triples[t], 0) && z.join(pairs[b], triples[t], 1)) diag.push([q, t, a, b]);
          for (let e = 0; e < 4; e++) {
            const s = +(!!(ord[b ^ 1] & (1 << (e ^ 1)))) + (!!(ord[a] & (1 << e)));
            if (s !== 1) continue;
            const rr = residual.get(fmt(minus(needSE, signatures[3][e])));
            if (rr) one.push([q, a, b, e, ...rr])
          }
        }
        // Adjacent NW quadruple, NE triple, SW double a, SE double b.
        if (!(ord[a ^ 1] & (1 << (b ^ 1))) || !side[0][a]) continue;
        const needNE = minus(minus(need, signatures[2][a]), signatures[3][b]);
        for (const t of byTrip[1].get(fmt(needNE)) || [])
          if (z.join(triples[t], pairs[b], 0) && z.join(p, triples[t], 1)) adj.push([q, t, a, b]);
      }
  }
  return {
    one,
    diag,
    adj,
    stats: z.stats()
  }
}

function quadDeep(n, data, quads, triples, pairs, d) {
  const z = cleanComparator(d, n),
    one = data.one.filter(([q, a, b]) => z.join(quads[q], pairs[a], 1) && z.join(quads[q], pairs[b], 0));
  const diag = data.diag.filter(([q, t, a, b]) => z.join(quads[q], pairs[a], 1) && z.join(quads[q], pairs[b], 0) &&
    z.join(triples[t], pairs[a], 0) && z.join(triples[t], pairs[b], 1));
  const adj = data.adj.filter(([q, t, a, b]) => z.join(quads[q], pairs[a], 0) && z.join(triples[t], pairs[b], 0) &&
    z.join(quads[q], triples[t], 1));
  return {
    one,
    diag,
    adj,
    stats: z.stats()
  }
}
const record = JSON.parse(fs.readFileSync(path.resolve(root, 'eleven/fifteen-four-hole-patterns.json'), 'utf8'));
const quads = record.patterns.map(q => q.map(cell => [Math.floor(cell / 15), cell % 15]));
const reports = [];
for (const n of [84, 79, 74, 69, 76, 71]) {
  let data = quadCandidates(n, quads, triples, pairs);
  const ledger = [
    [5, data.one.length, data.diag.length, data.adj.length, data.stats.unstable]
  ];
  for (const d of [7, 9, 11, 13, 15]) {
    data = quadDeep(n, data, quads, triples, pairs, d);
    ledger.push([d, data.one.length, data.diag.length, data.adj.length, data.stats.unstable]);
  }
  reports.push({
    n,
    ledger,
    data
  });
}
console.log(JSON.stringify(reports));
