import assert from 'node:assert/strict';
import {
  readFileSync
} from 'node:fs';
import {
  gunzipSync
} from 'node:zlib';
const read = name => readFileSync(new URL(name, import.meta.url), 'utf8');
const J = JSON.parse(read('verified-jin.json')).data;
const hard = [417, 834, 676, 360, 720];


function generators(J) {
  let v = [{
      kind: 'origin',
      den: 1,
      z: J.wt.map(() => 0)
    }],
    I = [...Array(11).keys()],
    w = J.wt,
    C = J.ten_times_inverse;
  for (let j = 0; j < 11; j++) v.push({
    kind: 'mark',
    j,
    den: 10 * w[j],
    z: I.map(i => 29 * C[i][j] - w[i] * w[j])
  });
  for (let r = 0; r < 2048; r++) {
    if (J.edges.some(([i, j]) => (r >> i & 1) && (r >> j & 1))) continue;
    let d = 10 - w.reduce((s, a, i) => s + a * (r >> i & 1), 0);
    if (d > 0) v.push({
      kind: 'row',
      m: r,
      d,
      den: 10 * d,
      z: I.map(i => -29 * C[i].reduce((s, z, j) => s + z * (r >> j & 1), 0) - w[i] * d)
    })
  }
  return v
}

function hull(J, V, num, den, allowed) {
  const I = [...Array(11).keys()],
    H = [417, 834, 676, 360, 720],
    N = BigInt,
    gcd = (a, b) => b ? gcd(b, a % b) : a < 0n ? -a : a;

  function norm(D, v, b, p) {
    const g = v.concat(b.map(a => a[1])).reduce(gcd, D),
      z = D / g % 2n ? 2n : 1n;
    return {
      D: D / g * z,
      v: v.map(a => a / g * z),
      b: b.map(([m, v]) => [m, v / g * z]).filter(z => z[1]),
      p
    }
  }

  function blend(S, c) {
    let D = S.reduce((a, s, i) => a + s.D * c[i], 0n),
      bad = {};
    for (let j = 0; j < S.length; j++)
      for (let [m, v] of S[j].b) bad[m] = (bad[m] || 0n) + v * c[j];
    return norm(D, I.map(i => S.reduce((a, s, j) => a + s.v[i] * c[j], 0n)), Object.entries(bad).map(([m, v]) => [+m, v]), [...new Set(S.flatMap(a => a.p))])
  }
  let P = V.map((x, i) => [x, i]).filter(([x]) => !H.includes(x.m) || allowed.includes(x.m)).map(([x, i]) => {
      let D = N(2 * den * x.den);
      return norm(D, I.map(j => D * N(J.wt[j]) + N(2 * num * x.z[j])), x.kind === 'row' ? [
        [x.m, N(2 * num * 29 * x.den / x.d)]
      ] : [], [i])
    }),
    neg = P.filter(x => x.v.some(v => v < 0n)),
    F = P.filter(x => x.v.every(v => v >= 0n));
  const axes = neg.map(x => {
    let a = I.filter(i => x.v[i] < 0n);
    if (a.length !== 1) throw Error('multi-negative');
    return a[0]
  });

  function det(M) {
    if (!M.length) return 1n;
    if (M.length === 1) return M[0][0];
    return M[0].reduce((a, z, j) => a + (j % 2 ? -1n : 1n) * z * det(M.slice(1).map(r => r.filter((_, i) => i !== j))), 0n)
  }
  for (let m = 1; m < 2 ** neg.length; m++) {
    let X = neg.filter((_, i) => m >> i & 1),
      ax = axes.filter((_, i) => m >> i & 1);
    if (new Set(ax).size < ax.length) continue;
    for (let y of P) {
      if (X.includes(y)) continue;
      let S = [...X, y],
        M = ax.map(i => S.map(q => q.v[i])),
        c = S.map((_, j) => (j % 2 ? -1n : 1n) * det(M.map(r => r.filter((_, i) => i !== j))));
      if (c.every(x => x < 0n)) c = c.map(q => -q);
      if (c.some(x => x <= 0n)) continue;
      let b = blend(S, c);
      if (b.v.every(x => x >= 0n)) F.push(b)
    }
  }

  function cut(F, w, prior = 0) {
    let pos = [],
      neg = [],
      out = [],
      tag = 1 << prior,
      bc = x => {
        let r = 0;
        while (x) {
          r++;
          x &= x - 1
        }
        return r
      };
    w.forEach((z, i) => {
      if (z > 0n) pos.push(i);
      if (z < 0n) neg.push(i);
      if (z >= 0n) out.push({
        ...F[i],
        locks: (F[i].locks || 0) | (z === 0n ? tag : 0)
      })
    });
    let Z = F.map(s => s.v.reduce((m, x, i) => m + (x === 0n ? 1 << i : 0), 0));
    for (let i of pos)
      for (let j of neg) {
        let a = F[i],
          b = F[j],
          com = (a.locks || 0) & (b.locks || 0);
        if (new Set(a.p.concat(b.p)).size > 2 + bc(com) + bc(Z[i] & Z[j])) continue;
        let c = blend([a, b], [-w[j], w[i]]);
        c.locks = com | tag;
        out.push(c)
      }
    return out
  }

  function g(F, R, prior = 0) {
    const w = F.map(s => N(den) * R.reduce((a, r) => a + s.v.reduce((z, q, i) => z + (r & J.R[i] ? 0n : q), 0n) + s.b.reduce((z, [m, q]) => z + (r & m ? 0n : q), 0n), 0n) - N(R.length * (10 * den - num)) * s.D);
    return cut(F, w, prior)
  }
  return {
    F,
    cut,
    g
  };
}

function integerMatrixWithDegrees(J, F, rows, Cnum, Cden, deltaNum, deltaDen, visit) {
  const halves = rows.filter(r => r.kind === 'half'),
    guards = rows.filter(r => r.kind !== 'half'),
    weight = halves.reduce((s, r) => s + r.w, 0),
    labs = [...new Set(F.flatMap(s => s.b.map(([r]) => r)).concat(J.R))],
    N = F.length,
    m = halves.length,
    I = labs.map((_, i) => i),
    ix = new Map(labs.map((r, i) => [r, i])),
    big = BigInt,
    ss = [];
  for (let state of F) {
    let D = Number(state.D),
      masks = J.R.concat(state.b.map(z => z[0])),
      w = state.v.concat(state.b.map(z => z[1])).map(Number);
    if (!Number.isInteger(D) || D > 1e6 || !w.every(v => Number.isSafeInteger(v) && v >= 0) || w.reduce((a, b) => a + b, 0) !== 29 * D) throw Error('Exact supply bound');
    const idx = masks.map(v => ix.get(v));

    function adj(z) {
      return masks.map(v => masks.reduce((a, t, i) => a + ((t & v) === 0 ? z[i] : 0), 0))
    }
    const X = [],
      B = new Float64Array(m * labs.length);
    for (let h = 0; h < m; h++) {
      let [M, p, r, t] = halves[h].r, base = masks.map((_, i) => i === p ? r : i < 11 ? 2 * J.wt[i] * (M >> i & 1) : 0);

      function choose(scores) {
        if (scores.some(v => !Number.isSafeInteger(v))) throw Error('Priority overflow');
        let order = [...masks.keys()].sort((i, j) => scores[i] - scores[j] || Number(!(M >> i & 1)) - Number(!(M >> j & 1)) || Number(i !== p) - Number(j !== p) || i - j),
          x = w.map(() => 0),
          left = 29 * D / 2;
        for (let j of order) {
          x[j] = Math.min(left, w[j]);
          left -= x[j]
        }
        if (left !== 0) throw Error('Half did not fit');
        return x
      }
      let x = choose(adj(base)),
        y = choose(adj(base.map((v, i) => 9 * D * v + 2 * x[i])));
      x = x.map((z, i) => (4 - t) * z + t * y[i]);
      if (x.reduce((a, b) => a + b, 0) !== 58 * D || x.some((v, i) => v < 0 || v > 4 * w[i])) throw Error('Real half box');
      for (let l of I) {
        let y = 0;
        for (let i = 0; i < masks.length; i++)
          if (!(masks[i] & labs[l])) y += x[i];
        B[h * labs.length + l] = y
      }
      X.push(x);
    }
    const moment = guards.map(g => {
      let c = masks.indexOf(g.m),
        avail = masks.reduce((a, r, i) => a + ((r & g.m) === 0 ? w[i] : 0), 0);
      return [c < 0 ? 0n : big(w[c]), big(deltaDen) * big(avail) - big(29 * deltaNum) * state.D]
    });
    ss.push({
      D: state.D,
      idx,
      X,
      B,
      moment,
      dim: w.length
    });
  }
  let pos = new Set,
    positive = 0;
  for (let i = 0, p = 0; i < N; i++)
    for (let j = 0; j <= i; j++, p++) {
      let a = ss[i],
        b = ss[j],
        part = 0,
        z = 0n;
      for (let h = 0; h < m; h++)
        for (let h1 = 0; h1 < b.dim; h1++) {
          let x = a.B[h * labs.length + b.idx[h1]],
            y = b.X[h][h1],
            w = halves[h].w,
            v = x * y * w;
          if (Number.isSafeInteger(v) && Number.isSafeInteger(part + v)) part += v;
          else {
            z += big(part) + big(x) * big(y) * big(w);
            part = 0
          }
        }
      let u = big(deltaDen) * (big(Cden) * (z + big(part)) - 26912n * big(weight) * big(Cnum) * a.D * b.D); // 16 * 1682
      for (let g = 0; g < guards.length; g++) {
        let [ma, sa] = a.moment[g], [mb, sb] = b.moment[g], guard = guards[g];
        u += big(Cden) * big(guard.w) * (guard.kind === 'degree' ? 464n * (a.D * sb + b.D * sa) : 16n * (ma * sb + mb * sa));
      }
      visit(i, j, u);
      if (u > 0n) {
        pos.add(i);
        pos.add(j);
        positive++
      }
    }
  return {
    N,
    active: [...pos].sort((a, b) => a - b),
    positive
  };
}


function independentCoefficient(J, a, b, rows, cap) {
  function materialize(s) {
    const m = [...J.R, ...s.b.map(e => e[0])],
      u = [...s.v, ...s.b.map(e => e[1])],
      D = s.D;

    function adjacency(values) {
      return m.map(q => m.reduce((z, p, i) => z + ((p & q) === 0 ? values[i] : 0n), 0n))
    }

    function greedy(priority, mask, pivot) {
      const order = m.map((_, i) => i).sort((i, j) => {
        if (priority[i] !== priority[j]) return priority[i] < priority[j] ? -1 : 1;
        if (((mask >> i) & 1) !== ((mask >> j) & 1)) return ((mask >> j) & 1) - ((mask >> i) & 1);
        if (i === pivot || j === pivot) return Number(j === pivot) - Number(i === pivot);
        return i - j;
      });
      let left = 29n * D / 2n;
      const x = u.map(() => 0n);
      for (const i of order) {
        x[i] = u[i] < left ? u[i] : left;
        left -= x[i]
      }
      assert.equal(left, 0n);
      return x;
    }

    function choose(seed) {
      const [mask, pivot, r, ratio] = seed;
      const base = m.map((_, i) => BigInt(i === pivot ? r : i < 11 ? 2 * J.wt[i] * ((mask >> i) & 1) : 0));
      const x = greedy(adjacency(base), mask, pivot);
      const y = greedy(adjacency(base.map((v, i) => 9n * D * v + 2n * x[i])), mask, pivot);
      return x.map((v, i) => BigInt(4 - ratio) * v + BigInt(ratio) * y[i]);
    }
    return {
      m,
      u,
      D,
      choose
    };
  }
  const A = materialize(a),
    B = materialize(b),
    [cn, cd] = cap.map(BigInt);
  let sum = 0n;
  for (const row of rows) {
    const w = BigInt(row.w);
    if (row.kind === 'half') {
      const x = A.choose(row.r),
        y = B.choose(row.r);
      let ordered = 0n;
      for (let i = 0; i < A.m.length; i++)
        for (let j = 0; j < B.m.length; j++) {
          if (!(A.m[i] & B.m[j])) ordered += x[i] * y[j];
        }
      sum += w * 59n * (cd * ordered - 2n * 116n ** 2n * cn * A.D * B.D);
    } else {
      const slack = s => s.m.reduce((v, q, i) => v + ((q & row.m) === 0 ? 59n * s.u[i] : 0n), -20n * 29n * s.D);
      const node = s => row.kind === 'degree' ? 29n * s.D : s.u[s.m.indexOf(row.m)] || 0n;
      sum += 16n * w * cd * (node(A) * slack(B) + node(B) * slack(A));
    }
  }
  return sum;
}

function gramVerifier(gram) {
  const scale = BigInt(gram.scale);
  assert(scale > 0n);
  assert.equal(gram.coordinates.length, gram.index.length);
  const vectors = new Map();
  for (let k = 0; k < gram.index.length; k++) {
    const row = gram.coordinates[k].map(BigInt);
    assert.equal(row.length, gram.dim);
    vectors.set(gram.index[k], row);
  }
  let positive = 0,
    comparisons = 0,
    activePairs = 0,
    control = false;

  function gramEntry(h, u, v) {
    let z = h * scale * scale;
    if (u && v)
      for (let k = 0; k < u.length; k++) z += u[k] * v[k];
    assert(z <= 0n, 'Positive signed Gram residual');
  }

  function visit(a, b, h) {
    if (h > 0n) {
      positive++;
      if (!control) {
        const zero = Array(gram.dim).fill(0n);
        assert.throws(() => gramEntry(h, zero, zero), /Positive signed Gram residual/);
        control = true;
      }
    }
    const u = vectors.get(a),
      v = vectors.get(b);
    if (u && v) activePairs++;
    gramEntry(h, u, v);
    comparisons++;
  }

  function result() {
    return {
      comparisons,
      positive,
      activePairs,
      gram_rows: vectors.size,
      gram_dimension: gram.dim
    }
  }
  return {
    visit,
    result
  };
}
const raw = JSON.parse(gunzipSync(Buffer.from(read('twenty-gram.json.gz.b64').trim(), 'base64')));
assert.equal(raw.length, 6);
const expectations = [
  ['none', [],
    [], 1
  ],
  ['one', [0],
    [0], 5
  ],
  ['two', [0, 1],
    [0, 1], 5
  ],
  ['opposite', [0, 1, 2],
    [0, 2], 10
  ],
  ['spread', [0, 1, 3],
    [0, 1, 3], 5
  ],
  ['four', [0, 1, 2, 3],
    [0, 1, 2, 3], 5
  ]
];

function patterns(allowed, needed) {
  const out = new Set();
  for (let mask = 0; mask < 32; mask++)
    for (let k = 0; k < 5; k++)
      for (const sign of [-1, 1]) {
        const rot = i => (k + sign * i + 5) % 5;
        const a = allowed.reduce((s, i) => s | (1 << rot(i)), 0),
          r = needed.reduce((s, i) => s | (1 << rot(i)), 0);
        if ((mask & ~a) === 0 && (r & mask) === r) out.add(mask);
      }
  return [...out].sort((a, b) => a - b);
}
const V = generators(J),
  all = new Set();
assert.equal(V.length, 104);
for (let i = 0; i < 11; i++)
  for (let j = 0; j < 11; j++) {
    let v = 0;
    for (let k = 0; k < 11; k++) v += ((J.R[i] >> k) & 1) * J.ten_times_inverse[k][j];
    assert.equal(v, i === j ? 10 : 0);
  }
for (const s of V) {
  const entries = J.wt.map((w, i) => 59 * s.den * w + 10 * s.z[i]);
  assert(entries.every(v => v !== 0));
  assert(entries.filter(v => v < 0).length <= 1);
}
const endpointSeeds = J.two_unit_endpoint_enumeration['29'].attainers;
const results = [];
for (let k = 0; k < 6; k++) {
  const [name, a, r, count] = expectations[k], b = raw[k], patternsHere = patterns(a, r);
  assert.equal(b.name, name);
  assert.deepEqual(b.allowed, a.map(i => hard[i]));
  assert.deepEqual(b.needed, r.map(i => hard[i]));
  assert.equal(patternsHere.length, count);
  for (const p of patternsHere) {
    assert(!all.has(p));
    all.add(p)
  }
  const V0 = hull(J, V, 10, 59, b.allowed),
    F = b.needed.length ? V0.g(V0.F, b.needed) : V0.F;
  for (const row of b.rows) {
    assert(Number.isSafeInteger(row.w) && row.w > 0);
    if (row.kind === 'half') {
      const [m, p, rem, t] = row.r;
      assert(endpointSeeds.some(v => v[0] === m && v[1] === p && v[2] === rem));
      assert(Number.isInteger(t) && 0 <= t && t <= 4)
    } else if (row.kind === 'degree') assert(b.needed.includes(row.m));
    else {
      assert.equal(row.kind, 'moment');
      assert(V.some(v => v.kind === 'row' && v.m === row.m))
    }
  }
  const verifier = gramVerifier(b.gram);
  const selected = new Set([0, 1, F.length - 1, Math.floor(F.length / 2), b.gram.index[0], b.gram.index.at(-1)].filter(i => i !== undefined));
  const M = integerMatrixWithDegrees(J, F, b.rows, ...b.cap, 20, 59, (i, j, h) => {
    if (selected.has(i) && selected.has(j)) assert.equal(independentCoefficient(J, F[i], F[j], b.rows, b.cap), h);
    verifier.visit(i, j, h);
  });
  assert.deepEqual(b.cap, raw[0].cap);
  assert.equal(M.N, b.vertices);
  assert.equal(M.positive, b.positive);
  assert.deepEqual(M.active, b.gram.index);
  const result = verifier.result();
  results.push({
    name,
    support_patterns: patternsHere,
    source_vertices: V0.F.length,
    guarded_vertices: F.length,
    half_policies: b.rows.filter(r => r.kind === 'half').length,
    degree_multipliers: b.rows.filter(r => r.kind !== 'half'),
    ...result
  });
}
assert.deepEqual([...all].sort((a, b) => a - b), Array.from({
  length: 31
}, (_, i) => i));
const allFive = hull(J, V, 10, 59, hard);
assert.equal(allFive.g(allFive.F, hard).length, 0);
console.log(JSON.stringify({
  threshold: '20/59',
  non_three_colorable_cap: raw[0].cap.join('/'),
  unrestricted_chromatic_cap: '1/50',
  all_five_unguarded_vertices: allFive.F.length,
  all_five_guarded_vertices: 0,
  comparisons: results.reduce((s, r) => s + r.comparisons, 0),
  results
}, null, 2));
