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

function finiteTenPairs(n, triples, pairs) {
  const colors = pairs.map(p => [0, 1, 2, 3].map(k => colour(n, reflect(n, k, p)))),
    trips = triples.map(p => [0, 1, 2, 3].map(k => colour(n, reflect(n, k, p))));
  let rows = [
    [],
    []
  ];
  for (const [mode, b] of [
      [0, 3],
      [1, 1]
    ]) {
    const map = new Map();
    for (let i = 0; i < triples.length; i++) {
      const key = fmt(trips[i][b]);
      if (!map.has(key)) map.set(key, []);
      map.get(key).push(i)
    }
    for (let i = 0; i < 4; i++)
      for (let j = 0; j < 4; j++) {
        const need = minus(minus(wanted(n, 10), colors[i][mode === 0 ? 1 : 2]), colors[j][mode === 0 ? 2 : 3]);
        for (let a = 0; a < triples.length; a++)
          for (const x of map.get(fmt(minus(need, trips[a][0]))) || []) rows[mode].push([a, x, i, j])
      }
  }
  const ledger = [
    [0, rows.map(u => u.length)]
  ];
  for (const d of [5, 7, 9, 11, 13, 15]) {
    const z = finiteMatch(n, d);
    rows = rows.map((l, mode) => l.filter(([a, b, i, j]) => {
      const [nw, ne, sw, se] = mode === 0 ? [triples[a], pairs[i], pairs[j], triples[b]] : [triples[a],
        triples[b], pairs[i], pairs[j]
      ];
      return z.join(sw, se, 1) && z.join(ne, se, 0) && z.join(nw, ne, 1) && z.join(nw, sw, 0)
    }));
    ledger.push([d, rows.map(q => q.length)])
  }
  return {
    n,
    rows,
    ledger
  }
}

function looseProjection(depth, pairs, triples) {
  const z = strip(depth);
  const input = [],
    groups = new Map();
  const indexOf = (points) => {
    const key = JSON.stringify(points.filter(([x, y]) => y < depth).sort((a, b) => a[0] - b[0] || a[1] - b[1]));
    if (!groups.has(key)) {
      groups.set(key, input.length);
      input.push(JSON.parse(key))
    }
    return groups.get(key)
  };
  const ids = triples.map(t => [indexOf(t), indexOf(transpose(t))]);
  const ordinary = pairs.map(q => indexOf(q));

  function history(points, minimum) {
    let cur = z.prefix(points, minimum),
      seen = new Map(),
      arr = [];
    for (let k = minimum; k < 80; k++) {
      const key = k % 6 + ':' + [...cur].sort((a, b) => a - b).join(',');
      if (seen.has(key)) {
        const a = seen.get(key);
        if (k - a !== 6) throw Error('period');
        return {
          base: a,
          min: minimum,
          arr,
          get(k2) {
            return k2 - minimum < arr.length ? k2 - minimum : a - minimum + (k2 - a) % 6
          }
        }
      }
      seen.set(key, k);
      arr.push(cur);
      cur = z.next(cur, 0)
    }
    throw Error('no repeat')
  }
  const left = input.map(x => history(x, 15)),
    right = pairs.map(x => history(x, 13));
  let L = Math.max(...left.map(x => x.base)),
    R = Math.max(...right.map(x => x.base));
  const rp = right.map(q => q.arr.map(v => z.partners(v))),
    after = new Map();
  const hit = (a, b) => {
    let [c, d] = a.size < b.size ? [a, b] : [b, a];
    for (const k of c)
      if (d.has(k)) return true;
    return false
  };
  const cached = new Map();

  function screen(n, a, b) {
    const key = n + ':' + a + ':' + b;
    if (cached.has(key)) return cached.get(key);
    const l = left[a],
      r = right[b];
    const clean = hit(l.arr[l.get(n - 15)], rp[b][r.get(13)]);
    let residue = 0n;
    for (let x = 15; x < n - 15; x++) {
      const k = l.get(x),
        ri = r.get(n - x - 3);
      for (let y = 0; y < depth; y++) {
        const bit = 1n << BigInt(6 * (x % 6) + y % 6);
        if (residue & bit) continue;
        const ckey = a + ':' + k + ':' + y;
        if (!after.has(ckey)) after.set(ckey, z.next(l.arr[k], 1 << y));
        if (hit(after.get(ckey), rp[b][ri])) residue |= bit
      }
    }
    const val = {
      clean,
      residue
    };
    cached.set(key, val);
    return val
  }
  return {
    screen,
    ids,
    ordinary,
    L,
    R,
    groups: input.length
  }
}

function oneTriple(n, sys, triples, pairs) {
  const holes = new Map();
  for (let r = 0; r < 6; r++)
    for (let c = 0; c < 6; c++) {
      const code = fmt(colour(n, [
        [r, c]
      ]));
      if (!holes.has(code)) holes.set(code, []);
      holes.get(code).push([r, c])
    }
  const verts = [1, 2, 3].map(k => pairs.map(p => colour(n, reflect(n, k, p))));
  const wanted10 = wanted(n, 10);
  const accepted = [];
  let before = 0;
  for (let i = 0; i < triples.length; i++) {
    const tcol = colour(n, triples[i]);
    for (let ne = 0; ne < 4; ne++)
      for (let sw = 0; sw < 4; sw++)
        for (let se = 0; se < 4; se++) {
          let remain = minus(minus(minus(minus(wanted10, tcol), verts[0][ne]), verts[1][sw]), verts[2][se]);
          let candidates = holes.get(fmt(remain));
          if (!candidates) continue;
          let e = [sys.screen(n, sys.ids[i][1], ne ^ 1), sys.screen(n, sys.ids[i][0], sw), sys.screen(n, sys
            .ordinary[sw ^ 1], se ^ 1), sys.screen(n, sys.ordinary[ne], se)];
          const dirty = e.flatMap((v, j) => v.clean ? [] : [j]);
          before += candidates.length;
          if (dirty.length > 1) continue;
          for (const [r, c] of candidates) {
            const coords = [
              [c, r],
              [r, c],
              [c, (n - 1 - r) % 6],
              [r, (n - 1 - c) % 6]
            ];
            let opts = [];
            if (!dirty.length) opts.push(4);
            for (let k = 0; k < 4; k++)
              if (!dirty.length || dirty[0] === k) {
                const [x, y] = coords[k];
                if (e[k].residue & (1n << BigInt(6 * x + y))) opts.push(k)
              } if (opts.length) accepted.push([i, ne, sw, se, r, c, opts])
          }
        }
  }
  return {
    n,
    before,
    accepted
  }
}

const pairsOfTriples = [30, 35, 40, 45].map(n => finiteTenPairs(n, triples, pairs));
for (const run of pairsOfTriples)
  if (run.rows.some(a => a.length)) throw Error('two-triple witnesses remain');
const forty = oneTriple(40, looseProjection(5, pairs, triples), triples, pairs);
if (forty.accepted.length) throw Error('forty-side loose witness remains');
console.log(JSON.stringify({
  pairsOfTriples,
  forty
}));
