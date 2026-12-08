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

function finiteMatch(n, d) {
  const z = strip(d),
    left = new Map(),
    right = new Map(),
    memo = new Map(),
    req = 2 ** d - 1,
    base = 2 ** (d + 2),
    R = n - 17;

  function name(p, axis) {
    const pts = axis ? transpose(p) : p.slice();
    return JSON.stringify(pts.filter(v => v[1] < d).sort((a, b) => a[0] - b[0] || a[1] - b[1]))
  }

  function partners(q) {
    if (right.has(q)) return right.get(q);
    const p = JSON.parse(q);
    let h0 = 0,
      h1 = 0;
    for (const [x, y] of p) {
      if (x === R + 1) h0 |= 1 << y;
      if (x === R) h1 |= 1 << y
    }
    const set = new Set();
    for (const v of z.prefix(p, R)) {
      const x = Math.floor(v / base),
        y = v % base;
      if ((x & h1) || (y & h0)) continue;
      for (let i = 0; i < 4; i++)
        for (let j = 0; j < 4; j++) {
          const a = (req & ~y & ~h0) | (i << d),
            b = (req & ~x & ~h1) | (j << d);
          if (!((a & y) || (b & x))) set.add(a * base + b)
        }
    }
    right.set(q, set);
    return set
  }

  function join(a, b, k) {
    let u = name(a, k),
      v = name(b, k);
    if (u > v)[u, v] = [v, u];
    const key = u + ';' + v;
    if (!memo.has(key)) {
      if (!left.has(u)) left.set(u, z.prefix(JSON.parse(u), 15));
      memo.set(key, intersect(left.get(u), partners(v)))
    }
    return memo.get(key)
  }
  return {
    join
  }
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
  const left = proj.map(q => z.prefix(q, 15)),
    right = proj.map(p => {
      const R = n - 17,
        req = 2 ** depth - 1,
        base = 2 ** (depth + 2);
      let h0 = 0,
        h1 = 0;
      for (const [x, y] of p) {
        if (x === R) h1 |= 1 << y;
        if (x === R + 1) h0 |= 1 << y
      }
      const set = new Set();
      for (const v of z.prefix(p, R)) {
        const x = Math.floor(v / base),
          y = v % base;
        if ((x & h1) || (y & h0)) continue;
        for (let i = 0; i < 4; i++)
          for (let j = 0; j < 4; j++) {
            const a = (req & ~y & ~h0) | (i << depth),
              b = (req & ~x & ~h1) | (j << depth);
            if (!((a & y) || (b & x))) set.add(a * base + b)
          }
      }
      return set
    });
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
  const left = points.map(q => s.prefix(q, 15)),
    right = points.map(p => {
      const R = n - 17,
        req = 2 ** depth - 1,
        base = 2 ** (depth + 2);
      let h0 = 0,
        h1 = 0;
      for (const [x, y] of p) {
        if (x === R) h1 |= 1 << y;
        if (x === R + 1) h0 |= 1 << y
      }
      const set = new Set();
      for (const v of s.prefix(p, R)) {
        const x = Math.floor(v / base),
          y = v % base;
        if ((x & h1) || (y & h0)) continue;
        for (let i = 0; i < 4; i++)
          for (let j = 0; j < 4; j++) {
            const a = (req & ~y & ~h0) | (i << depth),
              b = (req & ~x & ~h1) | (j << depth);
            if (!((a & y) || (b & x))) set.add(a * base + b)
          }
      }
      return set
    });
  const ok = left.map(a => right.map(b => {
    for (const v of a)
      if (b.has(v)) return true;
    return false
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

function edgeDetails(n, arr, t, p) {
  const z = finiteMatch(n, 15),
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
    checkPeriod: false,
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
for (const n of [31, 34, 36, 39, 41, 44, 46, 49, 51, 54, 56, 59, 61, 64, 66]) {
  let tr = threeTriples(n, triples, pairs, 5).rows,
    loose = twoLoose(n, triples, pairs, 5).rows;
  const ledger = [
    [5, tr.length, loose.map(a => a.length)]
  ];
  for (const d of [7, 9, 11, 13, 15]) {
    const z = finiteMatch(n, d);
    tr = tr.filter(([a, b, c, i]) => z.join(triples[b], pairs[i], 0) && z.join(triples[c], pairs[i], 1) && z.join(
      triples[a], triples[b], 1) && z.join(triples[a], triples[c], 0));
    loose = loose.map((list, mode) => list.filter(([a, b, i, j]) => {
      const [nw, ne, sw, se] = mode === 0 ? [triples[a], pairs[i], pairs[j], triples[b]] : [triples[a],
        triples[b], pairs[i], pairs[j]
      ];
      return +z.join(nw, ne, 1) + z.join(nw, sw, 0) + z.join(ne, se, 0) + z.join(sw, se, 1) >= 3
    }));
    ledger.push([d, tr.length, loose.map(a => a.length)]);
  }
  if (tr.length) throw Error('three-triple corner family remains');
  const raw = edgeDetails(n, loose, triples, pairs),
    cases = new Map();
  for (const [id, row] of raw.entries()) {
    const [a, b, i, j] = row.row;
    const cs = row.m === 0 ? [triples[a], pairs[i], pairs[j], triples[b]] : [triples[a], triples[b], pairs[i],
      pairs[j]
    ];
    for (const omit of (row.dirty === 4 ? [0, 1, 2, 3] : [row.dirty])) {
      const v = canonicalCase(n, cs, omit);
      if (!cases.has(v.key)) cases.set(v.key, v);
    }
  }
  if (n < 32 && cases.size) throw Error('narrow joint requires an additional seam check');
  const labels = [...cases.values()],
    proofs = [];
  for (let i = 0; i < labels.length; i += 10) {
    const cache = new Map(),
      z = strip(15);
    for (const v of labels.slice(i, i + 10)) {
      const proof = jointPath(n, v, cache, z);
      if (proof.possible) throw Error('same-corner compatibility remains');
      proofs.push({
        key: v.key,
        log: proof.log
      });
    }
  }
  records.push({
    n,
    ledger,
    proofs
  });
}
console.log(JSON.stringify(records));
