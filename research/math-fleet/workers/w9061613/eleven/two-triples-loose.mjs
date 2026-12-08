// Run with Node.js: node two-triples-loose.mjs WORKER_ROOT SUPPORT_PROFILES_DIRECTORY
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
const {
  cornerJoints,
  supportsAtLeft
} = await import(pathToFileURL(path.resolve(support, 'joint-corners.mjs')));
const triples = JSON.parse(fs.readFileSync(path.resolve(root, 'nine/triple-classification.json'), 'utf8')).triples;
const transpose = a => a.map(([x, y]) => [y, x]);
const same = (a, b) => a.size === b.size && [...a].every(k => b.has(k));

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

function twoLoose(n, triples, pairs, depth) {
  const N = triples.length,
    P = triples.concat(pairs),
    s = strip(depth);
  const groups = new Map(),
    points = [],
    ids = P.map(p => [p, transpose(p)].map(q => {
      const a = q.filter(v => v[1] < depth).sort((a, b) => a[0] - b[0] || a[1] - b[1]),
        x = JSON.stringify(a);
      if (!groups.has(x)) {
        groups.set(x, points.length);
        points.push(a)
      }
      return groups.get(x)
    }));
  const R = points.map(q => s.partners(s.prefix(q, 15))),
    L = points.map(q => {
      let a = s.prefix(q, 15);
      for (let k = 15; k < n - 17; k++) a = s.next(a, 0);
      let b = a;
      for (let j = 0; j < 6; j++) b = s.next(b, 0);
      if (a.size !== b.size || [...a].some(x => !b.has(x))) throw Error('period');
      return a
    });
  const ok = L.map(a => R.map(b => {
    for (const x of a)
      if (b.has(x)) return 1;
    return 0
  }));
  const edge = (a, b, k) => ok[ids[a][k]][ids[b][k]];
  const colors = P.map(p => [0, 1, 2, 3].map(k => colour(n, reflect(n, k, p))));
  const residues = new Map();
  for (let r = 0; r < 6; r++)
    for (let c = 0; c < 6; c++) {
      const k = fmt(colour(n, [
        [r, c]
      ]));
      if (!residues.has(k)) residues.set(k, []);
      residues.get(k).push(6 * r + c)
    }
  const rows = [
      [],
      []
    ],
    target = wanted(n, 11);
  for (let mode = 0; mode < 2; mode++)
    for (let i = 0; i < 4; i++)
      for (let j = 0; j < 4; j++) {
        let a = N + i,
          b = N + j;
        const k1 = mode === 0 ? 1 : 2,
          k2 = mode === 0 ? 3 : 1;
        const pairNeed = minus(minus(target, colors[a][k1]), colors[b][mode === 0 ? 2 : 3]);
        for (let x = 0; x < N; x++) {
          const n1 = minus(pairNeed, colors[x][0]);
          for (let y = 0; y < N; y++) {
            const c = mode === 0 ? edge(x, a, 1) + edge(x, b, 0) + edge(b, y, 1) + edge(a, y, 0) : edge(x, y, 1) +
              edge(x, a, 0) + edge(a, b, 1) + edge(y, b, 0);
            if (c < 3) continue;
            const extra = residues.get(fmt(minus(n1, colors[y][k2])));
            if (extra) rows[mode].push([x, y, i, j, ...extra])
          }
        }
      }
  return {
    n,
    depth,
    rows
  }
}

function solve(n, rows, depth, triples, pairs) {
  const z = cleanComparator(depth, n);
  const out = rows.map((arr, mode) => arr.filter(([a, b, i, j]) => {
    const [nw, ne, sw, se] = mode === 0 ? [triples[a], pairs[i], pairs[j], triples[b]] : [triples[a],
      triples[b], pairs[i], pairs[j]
    ];
    return +z.join(nw, ne, 1) + z.join(nw, sw, 0) + z.join(ne, se, 0) + z.join(sw, se, 1) >= 3
  }));
  return {
    rows: out,
    stats: z.stats()
  }
}

function edgeDetails(n, arr, t, p) {
  const z = cleanComparator(15, n),
    out = [];
  for (let m = 0; m < 2; m++)
    for (const row of arr[m]) {
      const [a, b, i, j, ...left] = row;
      const v = m === 0 ? [t[a], p[i], p[j], t[b]] : [t[a], t[b], p[i], p[j]];
      const dirty = [
        [0, 1, 1],
        [0, 2, 0],
        [2, 3, 1],
        [1, 3, 0]
      ].flatMap(([s, e, k], idx) => z.join(v[s], v[e], k) ? [] : [idx]);
      if (dirty.length > 1) throw Error('lost clean edges');
      out.push({
        m,
        row,
        dirty: dirty.length ? dirty[0] : 4
      })
    }
  return out
}

function canonicalCase(n, types, omit) {
  let best = null;
  const links = [
    [0, 1],
    [0, 2],
    [2, 3],
    [1, 3]
  ];
  for (let tr = 0; tr < 2; tr++)
    for (let fx = 0; fx < 4; fx++) {
      const turn = k => (tr ? (k % 2) * 2 + (k >> 1) : k) ^ fx;
      const next = Array(4);
      for (let k = 0; k < 4; k++) next[turn(k)] = types[k].map(([x, y]) => tr ? [y, x] : [x, y]).sort((a, b) => a[
        0] - b[0] || a[1] - b[1]);
      const a = links[omit].map(turn).sort();
      const edge = links.findIndex(l => l[0] === a[0] && l[1] === a[1]);
      const key = JSON.stringify([edge, next]);
      if (!best || key < best.key) best = {
        key,
        edge,
        types: next
      }
    }
  return best
}

function jointPath(n, profile, cache, z) {
  const domains = profile.types.map(p => {
    const key = JSON.stringify(p);
    if (!cache.has(key)) cache.set(key, cornerJoints(p).joints);
    return cache.get(key);
  });
  const ctl = {
    z,
    memo: new Map(),
    checkPeriod: true,
    periodChecks: 0,
    unstable: []
  };
  const links = [
    [0, 1, 1, 0],
    [2, 3, 1, 2],
    [0, 2, 0, 1],
    [1, 3, 0, 3]
  ].filter(link => link[3] !== profile.edge);
  const log = [domains.map(v => v.length)];
  for (let it = 0; it < 5; it++) {
    let changed = false;
    for (const [a, b, k, edge] of links)
      for (const [l, r] of [
          [a, b],
          [b, a]
        ]) {
        const left = new Set(domains[l].map(v => v[k])),
          right = new Set(domains[r].map(v => v[k]));
        const ok = supportsAtLeft(ctl, n, left, right, []);
        if (ok.size < left.size) {
          domains[l] = domains[l].filter(v => ok.has(v[k]));
          changed = true
        }
        log.push([edge, l, domains[l].length]);
        if (!domains[l].length) return {
          possible: false,
          log,
          checks: ctl.periodChecks,
          unstable: ctl.unstable.length
        };
      }
    if (!changed) break;
  }
  return {
    possible: true,
    log,
    checks: ctl.periodChecks,
    unstable: ctl.unstable.length
  };
}
const records = [];
for (const n of [84, 79, 74, 69, 76, 71]) {
  let {
    rows
  } = twoLoose(n, triples, pairs, 5);
  const ledger = [
    [5, rows.map(q => q.length)]
  ];
  for (const d of [7, 9, 11, 13, 15]) {
    const r = solve(n, rows, d, triples, pairs);
    if (r.stats.unstable) throw Error('unproved strip period');
    rows = r.rows;
    ledger.push([d, rows.map(a => a.length)]);
  }
  const raw = edgeDetails(n, rows, triples, pairs),
    cases = new Map();
  for (const [id, caseRow] of raw.entries()) {
    const [a, b, i, j] = caseRow.row;
    const types = caseRow.m === 0 ? [triples[a], pairs[i], pairs[j], triples[b]] : [triples[a], triples[b], pairs[
      i], pairs[j]];
    const missing = caseRow.dirty === 4 ? [0, 1, 2, 3] : [caseRow.dirty];
    for (const edge of missing) {
      const profile = canonicalCase(n, types, edge);
      if (!cases.has(profile.key)) cases.set(profile.key, {
        ...profile,
        instances: []
      });
      cases.get(profile.key).instances.push([id, edge]);
    }
  }
  const proofs = [],
    list = [...cases.values()];
  for (let k = 0; k < list.length; k += 8) {
    const cache = new Map(),
      z = strip(15);
    for (const v of list.slice(k, k + 8)) {
      const result = jointPath(n, v, cache, z);
      proofs.push({
        types: v.types,
        edge: v.edge,
        instances: v.instances,
        result
      });
    }
  }
  records.push({
    n,
    ledger,
    raw,
    proofs
  });
}
console.log(JSON.stringify(records));
