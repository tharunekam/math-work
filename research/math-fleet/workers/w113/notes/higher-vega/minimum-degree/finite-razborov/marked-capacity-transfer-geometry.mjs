// Exact clipping routines of the closed 20/59 verifier, parameterized by 10 - 29d.
export function generators(J) {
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

export function hull(J, V, num, den, allowed) {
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

