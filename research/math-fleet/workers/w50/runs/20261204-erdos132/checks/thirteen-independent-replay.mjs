// Independent replay of the two finite extension searches for the thirteen-site minimum.
// Inputs are the external classification data. The optional W50 receipts are read only after the replay.
import {
  readFileSync,
  writeFileSync
} from 'node:fs';
import {
  join
} from 'node:path';
import {
  createHash
} from 'node:crypto';
import assert from 'node:assert/strict';

function replayCore(pattern, sol, N) {
  function gcd(a, b) {
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    while (b) {
      let c = a % b;
      a = b;
      b = c
    }
    return a
  }

  function rat(x) {
    const [n, d = '1'] = String(x).split('/');
    return [BigInt(n), BigInt(d)]
  }

  if (![9, 10].includes(N) || pattern.length !== N * (N - 1) / 2) throw Error("incorrect core size");
  // Work in the integral power basis for U = scale * T. The external table gives the monic polynomial of T.
  function genericArithmetic(poly) {
    const degree = poly.length - 1,
      coeff = poly.map(rat);
    if (coeff[degree][0] !== 1n || coeff[degree][1] !== 1n) throw Error("nonmonic");
    let scale = 1n;
    for (const [_, den] of coeff) scale = scale / gcd(scale, den) * den;
    const monic = coeff.map(([n, d], i) => n * (scale ** BigInt(degree - i)) / d);
    const base = Array(degree).fill(0n),
      table = [],
      ids = new Map(),
      addition = new Map(),
      multiplication = new Map(),
      opposites = new Map(),
      inverses = new Map();

    function intern(xs, den = 1n) {
      if (!den) throw Error("division by zero");
      if (den < 0n) {
        xs = xs.map(x => -x);
        den = -den
      }
      let h = den;
      for (const x of xs) h = gcd(h, x);
      den /= h;
      xs = xs.map(x => x / h);
      const key = xs.join("/") + "@" + den;
      if (ids.has(key)) return ids.get(key);
      const id = table.length;
      ids.set(key, id);
      table.push([xs, den]);
      return id
    }

    function constant(n, d = 1n) {
      const v = base.slice();
      v[0] = n;
      return intern(v, d)
    }
    const z = constant(0n),
      one = constant(1n),
      two = constant(2n),
      half = constant(1n, 2n);
    const key = (x, y) => x > y ? y + "," + x : x + "," + y;

    function add(x, y) {
      if (x === z) return y;
      if (y === z) return x;
      const k = key(x, y);
      if (addition.has(k)) return addition.get(k);
      const [a, b] = table[x], [c, e] = table[y];
      const w = intern(a.map((n, j) => n * e + c[j] * b), b * e);
      addition.set(k, w);
      return w
    }

    function neg(x) {
      if (opposites.has(x)) return opposites.get(x);
      const [a, b] = table[x];
      const w = intern(a.map(n => -n), b);
      opposites.set(x, w);
      opposites.set(w, x);
      return w
    }
    const sub = (x, y) => add(x, neg(y));

    function mul(x, y) {
      if (x === z || y === z) return z;
      if (x === one) return y;
      if (y === one) return x;
      const k = key(x, y);
      if (multiplication.has(k)) return multiplication.get(k);
      const [a, b] = table[x], [c, e] = table[y];
      const w = Array(2 * degree - 1).fill(0n);
      for (let i = 0; i < degree; i++)
        for (let j = 0; j < degree; j++) w[i + j] += a[i] * c[j];
      for (let i = w.length - 1; i >= degree; i--)
        if (w[i])
          for (let j = 0; j < degree; j++) w[i - degree + j] -= w[i] * monic[j];
      const wId = intern(w.slice(0, degree), b * e);
      multiplication.set(k, wId);
      return wId
    }

    function read(x) {
      const a = Array.isArray(x) ? x : [x];
      let den = 1n;
      const v = a.map((s, i) => {
        let [n, d] = rat(s);
        d *= scale ** BigInt(i);
        den = den / gcd(den, d) * d;
        return [n, d]
      });
      const out = base.slice();
      v.forEach(([n, d], j) => out[j] = n * (den / d));
      return intern(out, den)
    }
    // Newton sums give the trace of each power of U. Apply Cayley-Hamilton to invert x.
    const powerSum = [BigInt(degree)];
    for (let k = 1; k < degree; k++) {
      let ps = -BigInt(k) * monic[degree - k];
      for (let i = 1; i < k; i++) ps -= monic[degree - i] * powerSum[k - i];
      powerSum.push(ps)
    }

    function trace(x) {
      const [v, d] = table[x];
      return constant(v.reduce((t, q, i) => t + q * powerSum[i], 0n), d)
    }

    function inv(x) {
      if (x === z) throw Error("zero inverse");
      if (inverses.has(x)) return inverses.get(x);
      const powers = [one],
        traces = [z],
        cs = [one];
      for (let k = 1; k <= degree; k++) {
        powers[k] = mul(powers[k - 1], x);
        traces[k] = trace(powers[k]);
        let s = z;
        for (let j = 1; j <= k; j++) s = add(s, mul(cs[k - j], traces[j]));
        cs.push(mul(constant(-1n, BigInt(k)), s))
      }
      let numerator = z;
      for (let i = 0; i < degree; i++) numerator = add(numerator, mul(cs[i], powers[degree - 1 - i]));
      const [vec, den] = table[cs[degree]], w = mul(numerator, constant(-den, vec[0]));
      if (mul(x, w) !== one) throw Error("Cayley-Hamilton inverse");
      inverses.set(x, w);
      return w
    }
    return {
      read,
      inv,
      mul,
      add,
      sub,
      neg,
      z,
      one,
      two,
      half
    }
  }
  // Rational and quadratic rows use the direct conjugate formula. All arithmetic is exact.
  function quadraticArithmetic() {
    let m = 0n,
      L = 1n,
      B = 0n;
    if (sol.f) {
      if (sol.f.length !== 3 || sol.f[2] !== '1') throw Error('not monic quadratic');
      const [bn, bd] = rat(sol.f[1]), [cn, cd] = rat(sol.f[0]);
      L = bd * cd / gcd(bd, cd);
      B = bn * (L / bd);
      m = B * B - 4n * cn * (L / cd) * L;
      if (!m) throw Error('repeated root');
      if (m > 0) {
        let lo = 0n,
          hi = m + 1n;
        while (hi - lo > 1n) {
          const k = (lo + hi) / 2n;
          if (k * k <= m) lo = k;
          else hi = k
        }
        if (lo * lo === m) throw Error('reducible polynomial')
      }
    }
    const table = [],
      keys = new Map(),
      plus = new Map(),
      times = new Map(),
      opps = new Map(),
      inverses = new Map();

    function number(a, b, d) {
      if (d === 0n) throw Error('division by zero');
      if (d < 0n) {
        d = -d;
        a = -a;
        b = -b
      }
      const g = gcd(d, gcd(a, b));
      a /= g;
      b /= g;
      d /= g;
      const key = `${a}:${b}:${d}`;
      let id = keys.get(key);
      if (id !== undefined) return id;
      id = table.length;
      keys.set(key, id);
      table.push([a, b, d]);
      return id
    }
    const z = number(0n, 0n, 1n),
      one = number(1n, 0n, 1n),
      two = number(2n, 0n, 1n),
      half = number(1n, 0n, 2n);
    const pair = (a, b) => a > b ? b + ',' + a : a + ',' + b;

    function add(x, y) {
      if (x === z) return y;
      if (y === z) return x;
      const key = pair(x, y);
      let id = plus.get(key);
      if (id !== undefined) return id;
      let [a, b, d] = table[x], [u, v, w] = table[y];
      id = number(a * w + u * d, b * w + v * d, d * w);
      plus.set(key, id);
      return id
    }

    function neg(x) {
      if (opps.has(x)) return opps.get(x);
      const [a, b, d] = table[x];
      const id = number(-a, -b, d);
      opps.set(x, id);
      opps.set(id, x);
      return id
    }
    const sub = (x, y) => add(x, neg(y));

    function mul(x, y) {
      if (x === z || y === z) return z;
      if (x === one) return y;
      if (y === one) return x;
      const key = pair(x, y);
      let id = times.get(key);
      if (id !== undefined) return id;
      const [a, b, d] = table[x], [u, v, w] = table[y];
      id = number(a * u + m * b * v, a * v + b * u, d * w);
      times.set(key, id);
      return id
    }

    function inv(x) {
      if (inverses.has(x)) return inverses.get(x);
      const [a, b, d] = table[x];
      const id = number(a * d, -b * d, a * a - b * b * m);
      if (mul(x, id) !== one) throw Error('conjugate inverse');
      inverses.set(x, id);
      return id
    }
    const root = sol.f ? number(-B, 1n, 2n * L) : z;

    function read(x) {
      if (!Array.isArray(x)) {
        const [a, b] = rat(x);
        return number(a, 0n, b)
      }
      if (x.length !== 2) throw Error('field vector');
      return add(read(x[0]), mul(read(x[1]), root))
    }

    return {
      read,
      inv,
      mul,
      add,
      sub,
      neg,
      z,
      one,
      two,
      half
    }
  }
  const {
    read,
    inv,
    mul,
    add,
    sub,
    neg,
    z,
    one,
    two,
    half
  } = (sol.f?.length ?? 2) > 3 ? genericArithmetic(sol.f) : quadraticArithmetic();
  const old = sol.lengths.map(read),
    palette = new Set(old),
    k = palette.size;
  if (k !== old.length || palette.has(z) || ![5, 6].includes(k)) throw Error('bad labels');
  const D = Array.from({
    length: N
  }, () => Array(N).fill(z));
  let q = 0;
  for (let i = 0; i < N; i++)
    for (let j = i + 1; j < N; j++) D[i][j] = D[j][i] = old[pattern[q++]];
  // Use inner products with two independent old vectors as coordinates. Check every old squared distance.
  const G = D.map((row, i) => row.map((d, j) => mul(half, sub(add(D[0][i], D[0][j]), d))));
  let u = 1,
    v = 2,
    h;
  while (v < N) {
    h = sub(mul(G[u][u], G[v][v]), mul(G[u][v], G[u][v]));
    if (h !== z) break;
    v++
  }
  if (v === N) throw Error('rank');
  const xx = mul(G[v][v], inv(h)),
    xy = mul(neg(G[u][v]), inv(h)),
    yy = mul(G[u][u], inv(h));

  function dual(x, y) {
    return [add(mul(xx, x), mul(xy, y)), add(mul(xy, x), mul(yy, y))]
  }

  function point(x, y) {
    const [p, r] = dual(x, y);
    return {
      x,
      y,
      p,
      r,
      n: add(mul(p, x), mul(r, y))
    }
  }

  function dist(a, b) {
    return sub(add(a.n, b.n), mul(two, add(mul(a.x, b.p), mul(a.y, b.r))))
  }
  const base = G[0].map((_, i) => point(G[u][i], G[v][i]));
  for (let i = 0; i < N; i++)
    for (let j = i; j < N; j++)
      if (dist(base[i], base[j]) !== D[i][j]) throw Error('Gram mismatch');
  const tri = [];
  for (let i = 0; i < N - 2; i++)
    for (let j = i + 1; j < N - 1; j++)
      for (let k = j + 1; k < N; k++) {
        const a = sub(base[j].p, base[i].p),
          b = sub(base[j].r, base[i].r),
          c = sub(base[k].p, base[i].p),
          d = sub(base[k].r, base[i].r),
          det = sub(mul(a, d), mul(b, c));
        if (det === z) continue;
        const w = mul(half, inv(det));
        tri.push({
          mask: (1 << i) | (1 << j) | (1 << k),
          aa: mul(d, w),
          ab: mul(neg(b), w),
          ba: mul(neg(c), w),
          bb: mul(a, w),
          j0: sub(D[0][j], D[0][i]),
          k0: sub(D[0][k], D[0][i])
        })
      }
  // Both cases require at least 2k-4 old anchors unless a triple has equal radii.
  // Reverse greedy tie-breaking is intentional; it gives an independent anchor cover.
  let masks = [];
  for (let i = 0; i < (1 << N); i++) {
    let ct = 0;
    for (let j = 0; j < N; j++)
      if (i >> j & 1) ct++;
    if (ct === 2 * k - 4) masks.push(i)
  }
  const anchors = [];
  while (masks.length) {
    let best = null,
      cov = 0;
    for (const t of [...tri].reverse()) {
      const n = masks.reduce((s, x) => s + Number((x & t.mask) === t.mask), 0);
      if (n > cov) {
        best = t;
        cov = n
      }
    }
    if (!best) throw Error('collinear obstruction');
    anchors.push(best);
    masks = masks.filter(x => (x & best.mask) !== best.mask)
  }
  // Two squared-distance differences give a 2-by-2 linear system for each candidate.
  const seen = new Set(base.map(p => p.x + ',' + p.y));
  const cand = [];
  const targets = new Map();

  function trial(t, di, dj, dk) {
    const b1 = add(t.j0, sub(di, dj)),
      b2 = add(t.k0, sub(di, dk));
    const x = add(mul(t.aa, b1), mul(t.ab, b2)),
      y = add(mul(t.ba, b1), mul(t.bb, b2));
    const key = x + ',' + y;
    if (seen.has(key)) return;
    seen.add(key);
    const p = point(x, y),
      row = [],
      fresh = new Map;
    for (const b of base) {
      const d = dist(p, b);
      row.push(d);
      if (!palette.has(d)) {
        fresh.set(d, (fresh.get(d) || 0) + 1);
        if (fresh.size > 7 - k) return
      }
    }
    const id = cand.length;
    cand.push({
      p,
      row
    });
    for (const [d, n] of fresh)
      if (n === 1) {
        if (!targets.has(d)) targets.set(d, []);
        targets.get(d).push(id)
      }
  }
  for (const t of tri) trial(t, z, z, z);
  for (const t of anchors)
    for (const a of old)
      for (const b of old)
        for (const c of old) trial(t, a, b, c);

  if (N === 9) {
    // The four deleted partners must have the same singleton new label at four distinct retained sites.
    let tried = 0,
      legal = 0,
      hits = 0;
    for (const [m, g] of targets)
      for (let a = 0; a < g.length; a++)
        for (let b = a + 1; b < g.length; b++)
          for (let c = b + 1; c < g.length; c++)
            for (let e = c + 1; e < g.length; e++) {
              tried++;
              const ar = [a, b, c, e].map(i => cand[g[i]]);
              if (new Set(ar.map(x => x.row.indexOf(m))).size !== 4) continue;
              const hist = new Map;
              const addEdge = x => hist.set(x, (hist.get(x) || 0) + 1);
              for (let i = 0; i < N; i++)
                for (let j = i + 1; j < N; j++) addEdge(D[i][j]);
              for (const s of ar)
                for (const x of s.row) addEdge(x);
              for (let i = 0; i < 4; i++)
                for (let j = i + 1; j < 4; j++) addEdge(dist(ar[i].p, ar[j].p));
              if ([...hist.values()].reduce((a, b) => a + b, 0) !== 78) throw Error("edge count");
              if (hist.size === 7 && hist.get(m) === 4) {
                legal++;
                if ([...hist.values()].sort((a, b) => a - b).join(',') === '4,4,14,14,14,14,14') hits++
              }
            }
    return {
      candidates: cand.length,
      tried,
      legal,
      hits,
      targetCount: targets.size,
      maximum: Math.max(0, ...[...targets.values()].map(g => g.length)),
      targetableSites: new Set([...targets.values()].flat()).size
    }

  }
  // Ten-core extensions add arbitrary triples. Test the whole thirteen-site histogram.
  let six = 0,
    seven = 0,
    minimum = Infinity;
  const profiles = {};
  const oldhist = new Map();
  for (let i = 0; i < N; i++)
    for (let j = i + 1; j < N; j++) {
      const x = D[i][j];
      oldhist.set(x, (oldhist.get(x) || 0) + 1)
    }
  for (let a = 0; a < cand.length; a++)
    for (let b = a + 1; b < cand.length; b++)
      for (let c = b + 1; c < cand.length; c++) {
        const hist = new Map(oldhist),
          edges = [];
        for (const q of [a, b, c]) edges.push(...cand[q].row);
        edges.push(dist(cand[a].p, cand[b].p), dist(cand[a].p, cand[c].p), dist(cand[b].p, cand[c].p));
        for (const d of edges) {
          hist.set(d, (hist.get(d) || 0) + 1);
          if (hist.size > 7) break
        }
        if (hist.size > 7) continue;
        if (hist.size === 6) six++;
        else if (hist.size === 7) seven++;
        else throw Error('five length set');
        const ar = [...hist.values()].sort((a, b) => a - b);
        if (ar.reduce((p, v) => p + v, 0) !== 78) throw Error('edge total');
        const key = ar.join(',');
        profiles[key] = (profiles[key] || 0) + 1;
        minimum = Math.min(minimum, ar.filter(x => x <= 13).length);
      }
  return {
    candidates: cand.length,
    six,
    seven,
    minimum: Number.isFinite(minimum) ? minimum : null,
    profiles
  }
}
const inputPaths = [
  'certificates/L9.json',
  'fifteen/solutions9.json',
  'data/L10.json',
  'data/solutions.json'
];

function readInput(root, relativePath) {
  const raw = readFileSync(join(root, relativePath));
  const gitPrefix = Buffer.from('blob ' + raw.length + '\0');
  return {
    data: JSON.parse(raw),
    gitBlob: createHash('sha1').update(gitPrefix).update(raw).digest('hex'),
    sha256: createHash('sha256').update(raw).digest('hex')
  };
}

function checkMatchingSelection() {
  const deletedMasks = [];
  for (let choice = 0; choice < 16; choice++) {
    let mask = 0;
    for (let i = 0; i < 4; i++) mask |= 1 << (2 * i + ((choice >> i) & 1));
    deletedMasks.push(mask);
  }
  let checked = 0;
  const satisfactoryChoices = Array(17).fill(0);

  function visit(vertices, selected) {
    if (selected.length === 4) {
      const sizes = deletedMasks.map(mask => selected.filter(edge => (edge & mask) === 0).length);
      const witnesses = sizes.filter(s => s === 1 || s === 2).length;
      if (witnesses === 0) throw Error('matching without a witness');
      satisfactoryChoices[witnesses]++;
      checked++;
      return;
    }
    if (vertices.length < 2 * (4 - selected.length)) return;
    const [u, ...others] = vertices;
    visit(others, selected);
    for (const v of others) {
      if (u < 8 && u % 2 === 0 && v === u + 1) continue;
      visit(others.filter(x => x !== v), [...selected, (1 << u) | (1 << v)]);
    }
  }
  visit(Array.from({
    length: 13
  }, (_, i) => i), []);
  assert.equal(checked, 109600);
  return {
    checked,
    satisfactoryChoices
  };
}

function smallMatchingLabels(pattern) {
  const edges = new Map();
  let i = 0;
  for (let a = 0; a < 9; a++)
    for (let b = a + 1; b < 9; b++) {
      const color = pattern[i++];
      if (!edges.has(color)) edges.set(color, []);
      edges.get(color).push([a, b]);
    }
  return [...edges.entries()].filter(([_, pairs]) =>
    pairs.length <= 2 && new Set(pairs.flat()).size === 2 * pairs.length).map(([k]) => k);
}

function run(root) {
  const inputs = inputPaths.map(path => readInput(root, path));
  const [patterns9, solutions9, patterns10, solutions10] = inputs.map(x => x.data);
  const expectedBlobs = ['1af9e30a2612fa9bbd7264b56d7a6e232ee03d31',
    '5ce4dbc4d289fea9be3faa707068c88035da2a5d', 'b49a49d183e5d6a8187af99674c472ea651765d8',
    '1846a0723a220a7f1db69ff42a62055ca57402cb'
  ];
  assert.deepEqual(inputs.map(record => record.gitBlob), expectedBlobs);
  const matching = checkMatchingSelection();
  const nine = [],
    ten = [],
    histograms = {};
  const flexible = [];
  let targetableSites = 0,
    candidateSites = 0,
    tried = 0,
    legal = 0,
    hits = 0,
    degree9 = 0;
  let six = 0,
    seven = 0,
    degree10 = 0,
    nonreal = [];
  for (const [index, pattern] of patterns9.patterns.entries()) {
    const row = solutions9.by_pattern[index],
      matchingLabels = smallMatchingLabels(pattern);
    if (row.flexible) {
      const counts = {};
      for (const d of pattern) counts[d] = (counts[d] || 0) + 1;
      flexible.push({
        pattern: index,
        edgeCounts: Object.values(counts).sort((a, b) => a - b)
      });
    }
    if (!matchingLabels.length) continue;
    if (!row.solutions?.length || row.flexible) throw Error('unsupported selected nine-site family');
    for (const [orbit, sol] of row.solutions.entries()) {
      const degree = (sol.f?.length ?? 2) - 1;
      const result = replayCore(pattern, sol, 9);
      nine.push({
        pattern: index,
        orbit,
        oldLabels: sol.lengths.length,
        degree,
        ...result
      });
      degree9 += degree;
      candidateSites += result.candidates;
      targetableSites += result.targetableSites;
      tried += result.tried;
      legal += result.legal;
      hits += result.hits;
      if (degree === 2) {
        const frac = s => {
          const [a, b = '1'] = s.split('/');
          return [BigInt(a), BigInt(b)]
        };
        const [bn, bd] = frac(sol.f[1]), [cn, cd] = frac(sol.f[0]);
        if (bn * bn * cd - 4n * cn * bd * bd < 0n) nonreal.push(index);
      }
    }
  }
  for (const [index, pattern] of patterns10.patterns.entries()) {
    for (const [orbit, sol] of solutions10[index].entries()) {
      const degree = (sol.f?.length ?? 2) - 1;
      const {
        profiles,
        ...result
      } = replayCore(pattern, sol, 10);
      ten.push({
        pattern: index,
        orbit,
        degree,
        ...result
      });
      for (const [key, value] of Object.entries(profiles)) histograms[key] = (histograms[key] || 0) + value;
      degree10 += degree;
      six += result.six;
      seven += result.seven;
    }
  }
  const minimum = Math.min(...ten.filter(x => x.minimum !== null).map(x => x.minimum));
  assert.deepEqual([nine.length, degree9, candidateSites, targetableSites, tried, legal, hits],
    [470, 528, 4997, 3060, 12863, 1129, 0]);
  assert.deepEqual([ten.length, degree10, six, seven, minimum, Object.keys(histograms).length],
    [229, 282, 50, 10049, 3, 252]);
  const sortedHistograms = Object.fromEntries(Object.entries(histograms).sort(([a], [b]) => a < b ? -1 : a >
    b ? 1 : 0));
  return {
    sourceRepository: 'alonamit1729/planar-distance-sets',
    sourceCommit: '2291ca086a40cbe91af37edcaaa608d5d0b4cab1',
    inputFiles: Object.fromEntries(inputPaths.map((p, i) => [p, {
      gitBlob: inputs[i].gitBlob,
      sha256: inputs[i].sha256
    }])),
    matching,
    nineSummary: {
      candidateSites,
      targetableSites,
      tried,
      legal,
      hits,
      degree: degree9,
      nonRealQuadraticRows: nonreal,
      flexible
    },
    tenSummary: {
      six,
      seven,
      minimum,
      degree: degree10,
      distinctHistograms: Object.keys(histograms).length
    },
    nine,
    ten,
    histograms: sortedHistograms
  };
}

function compare(referenceDirectory, result) {
  const nineRef = JSON.parse(readFileSync(join(referenceDirectory, 'thirteen-matching-nine.json')));
  const tenRef = JSON.parse(readFileSync(join(referenceDirectory, 'thirteen-seventh-independent.json')));
  assert.equal(result.nine.length, nineRef.rows.length);
  let differences = 0;
  result.nine.forEach((row, i) => {
    const ref = nineRef.rows[i];
    assert.deepEqual([row.pattern, row.orbit, row.degree, row.targetCount, row.maximum, row.tried, row
        .legal, row.hits
      ],
      [ref.pattern, ref.solution, ref.embeddings, ref.targetCount, ref.maximum, ref.tried, ref.legal,
        ref.hits.length
      ]);
    if (row.candidates !== ref.candidates) differences++;
  });
  assert.equal(differences, 66);
  assert.equal(result.ten.length, tenRef.rows.length);
  result.ten.forEach((row, i) => {
    const [pattern, orbit, degree, _, candidates, six, seven] = tenRef.rows[i];
    assert.deepEqual([row.pattern, row.orbit, row.degree, row.candidates, row.six, row.seven],
      [pattern, orbit, degree, candidates, six, seven]);
  });
  assert.deepEqual(result.histograms, Object.fromEntries(Object.entries(tenRef.profiles).map(([key, r]) => [
    key, r.count
  ])));
  return {
    nineOrbits: result.nine.length,
    nineIncidentalCandidateCountsDiffering: differences,
    tenOrbits: result.ten.length,
    tenHistograms: Object.keys(result.histograms).length
  };
}

const [root, output, referenceDirectory] = process.argv.slice(2);
if (!root || !output) throw Error(
  'Usage: node thirteen-independent-replay.mjs CLASSIFICATION/seven-distances OUTPUT.json [W50_RECEIPTS]');
const result = run(root);
if (referenceDirectory) result.comparison = compare(referenceDirectory, result);
writeFileSync(output, JSON.stringify(result, null, 2) + '\n');
console.log(JSON.stringify({
  matching: result.matching,
  nine: result.nineSummary,
  ten: result.tenSummary,
  comparison: result.comparison
}, null, 2));
