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

function corner(d) {
  const w = d + 2,
    ts = [],
    opts = Array.from({
      length: w * w
    }, () => []),
    core = [];
  for (let i = 0; i < d; i++)
    for (let j = 0; j < d; j++) {
      core.push(i * w + j);
      for (let a of [0, 2])
        for (let b of [0, 2]) {
          let ps = new Set();
          for (let k = 0; k < 3; k++) {
            ps.add((i + a) * w + j + k);
            ps.add((i + k) * w + j + b)
          }
          if (![...ps].some(z => Math.floor(z / w) < d && z % w < d)) continue;
          const t = ts.length;
          ts.push([...ps]);
          for (let z of ps) opts[z].push(t)
        }
    }
  const occ = new Uint8Array(w * w),
    blocked = new Uint16Array(ts.length);
  let nodes = 0;

  function change(z, s) {
    occ[z] += s;
    for (let t of opts[z]) blocked[t] += s
  }

  function search() {
    nodes++;
    let best = null;
    for (let z of core) {
      if (occ[z]) continue;
      let ways = [];
      for (let t of opts[z])
        if (!blocked[t]) {
          ways.push(t);
          if (best && ways.length >= best.length) break
        } if (!best || ways.length < best.length) {
        best = ways;
        if (!ways.length) return false
      }
    }
    if (!best) return true;
    for (let t of best) {
      for (let z of ts[t]) change(z, 1);
      let ok = search();
      for (let z of ts[t]) change(z, -1);
      if (ok) return true
    }
    return false
  }
  return {
    count: () => nodes,
    accept(ps) {
      for (let [r, c] of ps) change(r * w + c, 1);
      let ok = search();
      for (let [r, c] of ps) change(r * w + c, -1);
      return ok
    }
  }
}

function enumerateCornerHoles(d, budget, cap = 200000000) {
  const w = d + 2,
    ts = [],
    avail = Array.from({
      length: w * w
    }, () => []),
    core = [];
  for (let r = 0; r < d; r++)
    for (let c = 0; c < d; c++) {
      core.push(r * w + c);
      for (const [a, b] of [
          [0, 0],
          [0, 2],
          [2, 0],
          [2, 2]
        ]) {
        const cells = new Set();
        for (let k = 0; k < 3; k++) {
          cells.add((r + a) * w + c + k);
          cells.add((r + k) * w + c + b)
        }
        if (![...cells].some(v => Math.floor(v / w) < d && v % w < d)) continue;
        let i = ts.length;
        ts.push([...cells]);
        for (const v of cells) avail[v].push(i)
      }
    }
  const filled = new Uint8Array(w * w),
    blocked = new Uint16Array(ts.length),
    holes = [],
    discovered = Array.from({
      length: budget + 1
    }, () => new Set());
  let nodes = 0;

  function change(v, delta) {
    filled[v] += delta;
    for (const i of avail[v]) blocked[i] += delta
  }

  function search() {
    if (++nodes > cap) throw Error('search cap');
    let candidates = null,
      pivot = -1;
    for (const v of core)
      if (!filled[v]) {
        const a = [];
        for (const i of avail[v])
          if (!blocked[i]) {
            a.push(i);
            if (candidates && a.length >= candidates.length) break
          } if (!candidates || a.length < candidates.length) {
          pivot = v;
          candidates = a;
          if (!a.length) break
        }
      }
    if (pivot < 0) {
      discovered[holes.length].add(holes.slice().sort((a, b) => a - b).join(','));
      return
    }
    for (const t of candidates) {
      for (const v of ts[t]) change(v, 1);
      search();
      for (const v of ts[t]) change(v, -1)
    }
    if (holes.length < budget) {
      holes.push(pivot);
      change(pivot, 1);
      search();
      change(pivot, -1);
      holes.pop()
    }
  }
  search();
  return {
    nodes,
    found: discovered.map(ss => [...ss].map(k => k.split(',').map(Number).map(v => [Math.floor(v / w), v % w])))
  }
}

function localTriples(d, s9) {
  const sol = corner(d),
    ann = [],
    out = [];
  for (let x = 0; x < d; x++)
    for (let y = 0; y < d; y++)
      if (x >= 9 || y >= 9) ann.push([x, y]);
  for (const p of s9[3])
    if (sol.accept(p)) out.push(p);
  for (const p of s9[2])
    for (const v of ann) {
      const q = p.concat([v]);
      if (sol.accept(q)) out.push(q)
    }
  return {
    d,
    candidates: s9[3].length + s9[2].length * ann.length,
    visits: sol.count(),
    out
  }
}

function cornerJointsAt(n, points, limit = 3000000) {
  const w = n + 2,
    req = 2 ** n - 1,
    base = 2 ** w,
    rows = new Uint32Array(w),
    holeRows = new Uint32Array(w),
    available = Array.from({
      length: n * n
    }, () => []),
    optional = [];
  for (const [x, y] of points) {
    rows[x] |= 1 << y;
    holeRows[x] |= 1 << y
  }
  for (let x = 0; x < n; x++)
    for (let y = 0; y < n; y++)
      for (const a of [0, 1])
        for (const b of [0, 1]) {
          const masks = [1 << (y + 2 * b), 1 << (y + 2 * b), 1 << (y + 2 * b)];
          masks[2 * a] = 7 << y;
          if (masks.some((m, r) => holeRows[x + r] & m)) continue;
          const t = [x, ...masks];
          let used = false;
          for (let r = 0; r < 3 && x + r < n; r++)
            for (let j = y; j < Math.min(n, y + 3); j++)
              if (masks[r] & (1 << j)) {
                available[(x + r) * n + j].push(t);
                used = true
              }
          if (!used) optional.push(t);
        }
  const clear = t => !((rows[t[0]] & t[1]) || (rows[t[0] + 1] & t[2]) || (rows[t[0] + 2] & t[3]));
  const toggle = t => {
    for (let i = 0; i < 3; i++) rows[t[0] + i] ^= t[i + 1]
  };
  const joints = new Map();
  let nodes = 0,
    count = 0;

  function terminal(i) {
    if (i < optional.length) {
      terminal(i + 1);
      const t = optional[i];
      if (clear(t)) {
        toggle(t);
        terminal(i + 1);
        toggle(t)
      }
      return
    }
    count++;
    let ca = 0,
      cb = 0;
    for (let i = 0; i < w; i++) {
      if (rows[i] & (1 << n)) ca |= 1 << i;
      if (rows[i] & (1 << (n + 1))) cb |= 1 << i
    }
    const vertical = rows[n] * base + rows[n + 1],
      horizontal = ca * base + cb;
    joints.set(vertical + ':' + horizontal, [vertical, horizontal]);
  }

  function visit() {
    if (++nodes > limit) throw Error('corner joint node cap');
    let opts = null;
    for (let x = 0; x < n; x++) {
      let missing = req & ~rows[x];
      while (missing) {
        const y = 31 - Math.clz32(missing & -missing);
        missing &= missing - 1;
        const cand = available[x * n + y].filter(clear);
        if (!cand.length) return;
        if (opts === null || cand.length < opts.length) opts = cand;
        if (opts.length === 1) break
      }
      if (opts?.length === 1) break
    }
    if (!opts) {
      terminal(0);
      return
    }
    for (const t of opts) {
      toggle(t);
      visit();
      toggle(t)
    }
  }
  visit();
  return {
    nodes,
    enumerated: count,
    optional: optional.length,
    joints: [...joints.values()]
  };
}

function seamAtSide(patterns, half, side) {
  const z = strip(half),
    req = 2 ** half - 1,
    base = 2 ** (half + 2);

  function wanted(p) {
    const front = z.prefix(p, side - half - 2),
      out = new Set();
    let h0 = 0,
      h1 = 0;
    for (const [x, y] of p) {
      if (x === side - half - 1) h0 |= 1 << y;
      else if (x === side - half - 2) h1 |= 1 << y
    }
    for (const k of front) {
      const rx = Math.floor(k / base),
        ry = k % base;
      if ((rx & h1) || (ry & h0)) continue;
      for (let i = 0; i < 4; i++)
        for (let j = 0; j < 4; j++) {
          const a = (req & ~ry & ~h0) | (i << half),
            b = (req & ~rx & ~h1) | (j << half);
          if (!((a & ry) || (b & rx))) out.add(a * base + b);
        }
    }
    return out;
  }
  return patterns.map(p => [wanted(p), wanted(p.map(([x, y]) => [y, x]))]);
}

function threeDouble(pairs, joints, half, side) {
  const wanted = seamAtSide(pairs, half, side),
    reports = [];
  for (let se = 0; se < pairs.length; se++)
    for (const [v, h] of joints[se].joints) {
      const ne = [],
        sw = [];
      for (let i = 0; i < pairs.length; i++) {
        if (wanted[i][0].has(v)) ne.push(i);
        if (wanted[i][1].has(h)) sw.push(i)
      }
      for (const a of ne)
        for (const b of sw) reports.push({
          ne: a,
          sw: b,
          se,
          v,
          h
        });
    }
  return reports;
}

function shortStrip(n, d) {
  const z = strip(d),
    half = Math.floor(n / 2),
    R = n - half - 2,
    req = 2 ** d - 1,
    base = 2 ** (d + 2),
    front = new Map(),
    back = new Map(),
    answers = new Map(),
    names = new WeakMap();

  function pname(p, ax) {
    let nam = names.get(p);
    if (!nam) {
      nam = [p, transpose(p)].map(a => JSON.stringify(a.filter(v => v[1] < d).sort((a, b) => a[0] - b[0] || a[1] -
        b[1])));
      names.set(p, nam)
    }
    return nam[ax]
  }

  function prepare(q, y) {
    const key = q + ';' + y;
    if (back.has(key)) return back.get(key);
    const p = JSON.parse(q);
    let h0 = 0,
      h1 = 0;
    for (const [x, i] of p) {
      if (x === R) h1 |= 1 << i;
      if (x === R + 1) h0 |= 1 << i
    }
    if (y >= 0) {
      if (n % 2 !== 1) throw Error('middle hole on even side');
      h0 |= 1 << y
    }
    const s = new Set();
    for (const v of z.prefix(p, R)) {
      const x = Math.floor(v / base),
        y = v % base;
      if ((x & h1) || (y & h0)) continue;
      for (let i = 0; i < 4; i++)
        for (let j = 0; j < 4; j++) {
          const a = (req & ~y & ~h0) | (i << d),
            b = (req & ~x & ~h1) | (j << d);
          if (!((a & y) || (b & x))) s.add(a * base + b)
        }
    }
    back.set(key, s);
    return s
  }
  return function join(p, q, k, y = -1) {
    let a = pname(p, k),
      b = pname(q, k);
    if (a > b)[a, b] = [b, a];
    const key = a + ';' + b + ';' + y;
    if (!answers.has(key)) {
      if (!front.has(a)) front.set(a, z.prefix(JSON.parse(a), half));
      answers.set(key, intersect(front.get(a), prepare(b, y)))
    }
    return answers.get(key)
  }
}

function finiteSmallTen(n, triples, pairs) {
  const d = Math.floor(n / 2),
    join = shortStrip(n, d),
    need = wanted(n, 10),
    target = fmt(need),
    ans = {
      diag: [],
      adj: [],
      single: [],
      double: []
    };
  const sig = (k, p) => colour(n, reflect(n, k, p));
  const addMany = (...vs) => vs.reduce(plus);
  const colors = Array.from({
      length: 4
    }, (_, k) => pairs.map(p => sig(k, p))),
    three = Array.from({
      length: 4
    }, (_, k) => triples.map(p => sig(k, p)));
  const ordinary = pairs.map(a => pairs.map(b => [join(a, b, 0), join(a, b, 1)])),
    matched = triples.map(t => pairs.map(p => [join(t, p, 0), join(t, p, 1)]));
  for (let i = 0; i < pairs.length; i++)
    for (let j = 0; j < pairs.length; j++) { // diagonal NW,SE triples
      const table = new Map();
      for (let t = 0; t < triples.length; t++)
        if (matched[t][i][0] && matched[t][j][1]) {
          const k = fmt(three[3][t]);
          if (!table.has(k)) table.set(k, []);
          table.get(k).push(t)
        }
      const L = minus(minus(need, colors[1][i]), colors[2][j]);
      for (let t = 0; t < triples.length; t++)
        if (matched[t][i][1] && matched[t][j][0])
          for (const u of table.get(fmt(minus(L, three[0][t]))) || []) ans.diag.push([t, i, j, u]);
      if (!ordinary[i][j][1]) continue; // adjacent NW/NE triples, SW=i SE=j
      const tab = new Map();
      for (let u = 0; u < triples.length; u++)
        if (matched[u][j][0]) {
          const k = fmt(three[1][u]);
          if (!tab.has(k)) tab.set(k, []);
          tab.get(k).push(u)
        } const E = minus(minus(need, colors[2][i]), colors[3][j]);
      for (let t = 0; t < triples.length; t++)
        if (matched[t][i][0])
          for (const u of tab.get(fmt(minus(E, three[0][t]))) || [])
            if (join(triples[t], triples[u], 1)) ans.adj.push([t, u, i, j]);
    }
  if (n % 2) {
    const dirty = pairs.map(a => pairs.map(b => Array.from({
      length: d
    }, (_, y) => y).filter(y => join(a, b, 0, y))));
    const dirtyH = pairs.map(a => pairs.map(b => Array.from({
      length: d
    }, (_, y) => y).filter(y => join(a, b, 1, y))));
    for (let a = 0; a < pairs.length; a++)
      for (let b = 0; b < pairs.length; b++)
        for (let e = 0; e < pairs.length; e++) {
          if (!ordinary[b][e][1]) continue;
          const base = addMany(colors[1][a], colors[2][b], colors[3][e]);
          for (const y of dirty[a][e]) {
            const val = fmt(minus(minus(need, base), colour(n, [
              [d, n - 1 - y]
            ])));
            for (let t = 0; t < triples.length; t++)
              if (matched[t][a][1] && matched[t][b][0] && fmt(three[0][t]) === val) ans.single.push([t, a, b, e,
                y])
          }
        }
    for (let x = 0; x < pairs.length; x++)
      for (let a = 0; a < pairs.length; a++)
        for (let b = 0; b < pairs.length; b++)
          if (ordinary[x][b][0])
            for (let e = 0; e < pairs.length; e++)
              if (ordinary[a][e][0]) {
                const v = addMany(colors[0][x], colors[1][a], colors[2][b], colors[3][e]);
                for (const y of dirtyH[x][a])
                  for (const z of dirtyH[b][e])
                    if (fmt(plus(v, colour(n, [
                        [y, d],
                        [n - 1 - z, d]
                      ]))) === target) ans.double.push([x, a, b, e, y, z])
              }
  }
  return ans
}
const small = enumerateCornerHoles(9, 3);
const reports = [];
for (const n of [20, 25]) {
  const d = Math.floor(n / 2),
    local = localTriples(d, small.found),
    pairs = [],
    joints = [];
  for (const p of small.found[2]) {
    const r = cornerJointsAt(d, p);
    if (r.joints.length) {
      pairs.push(p);
      joints.push(r)
    }
  }
  const ordinary = threeDouble(pairs, joints, d, n);
  if (ordinary.length) throw Error('isolated rich quadrant could remain');
  const cases = finiteSmallTen(n, local.out, pairs);
  if (Object.values(cases).some(rows => rows.length)) throw Error('unrefuted short-board geometry');
  reports.push({
    n,
    d,
    doublePatterns: pairs,
    threePatternCount: local.out.length,
    threePatternVisits: local.visits,
    doubleJoints: joints.reduce((u, j) => u + j.joints.length, 0),
    ordinary,
    cases
  });
}
console.log(JSON.stringify(reports));
