export function diagonalEquality(V, terms, rec, B, parts) {
  const N = V.length,
    S = V.map(v => BigInt(v.reduce((s, x) => s + x, 0))),
    W = terms.reduce((s, t) => s + t.a, 0n);
  const g = (a, b) => {
      while (b)[a, b] = [b, a % b];
      return a;
    },
    l = S.reduce((a, b) => a / g(a, b) * b, 1n),
    d = S.map((x, i) => l * BigInt(rec.scaling?.[i] ?? 1) / x),
    at = (i, j) => i * (i - 1) / 2 + j,
    sign = new Int8Array(N * (N - 1) / 2),
    parent = S.map((_, i) => i);

  function find(i) {
    while (parent[i] !== i) {
      parent[i] = parent[parent[i]];
      i = parent[i];
    }
    return i;
  }
  const gap = (i, j) => 4n * W * S[i] * S[j] - 25n * terms.reduce((s, t) => s + t.a * BigInt(t.Y[i].reduce((a,
    x, k) => a + x * t.D[j][k], 0)), 0n);
  const slack = S.map((_, i) => d[i] * gap(i, i));
  let negatives = 0;
  for (let i = 0; i < N; i++)
    for (let j = 0; j < i; j++) {
      const z = gap(i, j);
      if (z > 0n) sign[at(i, j)] = 1;
      if (z < 0n) {
        slack[i] += z * d[j];
        slack[j] += z * d[i];
        parent[find(i)] = find(j);
        negatives++;
      }
    }
  if (slack.some(x => x < 0n) || negatives !== rec.negative_pairs) throw Error('false scaled diagonal');
  const groups = new Map();
  for (let i = 0; i < N; i++) {
    const k = find(i);
    if (!groups.has(k)) groups.set(k, []);
    groups.get(k).push(i);
  }
  const E = [];
  let slackKilled = 0,
    internalKilled = 0;
  for (const C of groups.values()) {
    if (C.some(i => slack[i] > 0n)) {
      slackKilled++;
      continue;
    }
    if (C.some((i, m) => C.slice(0, m).some(j => sign[at(i, j)] > 0))) {
      internalKilled++;
      continue;
    }
    E.push(C);
  }
  const vertices = E.map(C => {
      const v = V[0].map((_, k) => C.reduce((a, i) => a + d[i] * BigInt(V[i][k]), 0n)),
        r = v.reduce(g, 0n);
      return v.map(x => {
        const y = Number(x / r);
        if (!Number.isSafeInteger(y) || BigInt(y) * r !== x) throw Error('bad contracted vertex');
        return y;
      });
    }),
    contacts = [];
  for (let i = 0; i < E.length; i++)
    for (let j = 0; j < i; j++)
      if (!E[i].some(a => E[j].some(b => sign[at(Math.max(a, b), Math.min(a, b))] > 0))) contacts.push([i,
      j]);
  return {
    kind: 'entry',
    size: N,
    vertices,
    nonbalanced: vertices.flatMap((v, i) => parts(v, B.nb) ? [] : [i]),
    contacts,
    signed: {
      method: 'scaled-diagonal',
      negative_edges: negatives,
      components: groups.size,
      killed_by_slack: slackKilled,
      killed_by_positive_internal_edge: internalKilled,
      active_components: E
    }
  };
}

export function schurEqualityDirections(vertices, steps, terminal, terms, nb, parts) {
  const N = vertices.length,
    n = vertices[0].length,
    S = vertices.map(v => BigInt(v.reduce((a, b) => a + b, 0))),
    wt = terms.reduce((v, t) => v + t.a, 0n),
    gcd = (a, b) => {
      a = a < 0n ? -a : a;
      b = b < 0n ? -b : b;
      while (b)[a, b] = [b, a % b];
      return a;
    };
  const frac = (a, b = 1n) => {
      if (b <= 0n) throw Error('nonpositive denominator');
      const g = gcd(a, b);
      return [a / g, b / g];
    },
    add = (a, b) => frac(a[0] * b[1] + b[0] * a[1], a[1] * b[1]);
  const eliminated = new Set(steps.map(r => r.i)),
    free = [];
  for (let i = 0; i < N; i++)
    if (!eliminated.has(i) && terminal[i][i] === 0n) free.push(i);
  for (const q of steps)
    if (q.d === 0n) {
      if (q.links.length) throw Error('zero Schur pivot with negative neighbor');
      free.push(q.i);
    } free.sort((a, b) => a - b);
  const indices = free.map(anchor => {
    const z = new Map([
      [anchor, [1n, 1n]]
    ]);
    for (let at = steps.length - 1; at >= 0; at--) {
      const q = steps[at];
      if (!q.d) continue;
      let t = [0n, 1n];
      for (const [j, b] of q.links) {
        const u = z.get(j);
        if (u) t = add(t, frac((-b) * u[0], u[1] * q.d));
      }
      if (t[0]) z.set(q.i, t);
    }
    const values = [...z].map(([i, [a, b]]) => [i, frac(a, b * S[i])]),
      l = values.reduce((m, r) => m / gcd(m, r[1][1]) * r[1][1], 1n),
      v = values.map(([i, [a, b]]) => [i, a * l / b]),
      g = v.reduce((p, r) => gcd(p, r[1]), 0n);
    return v.map(([i, a]) => [i, a / g]);
  });
  const dot = (a, b) => a.reduce((s, x, i) => s + BigInt(x) * BigInt(b[i]), 0n),
    cache = new Map();

  function entry(i, j) {
    const k = Math.max(i, j) * N + Math.min(i, j);
    if (!cache.has(k)) cache.set(k, 4n * wt * S[i] * S[j] - 25n * terms.reduce((s, t) => s + t.a * dot(t.Y[i],
      t.D[j]), 0n));
    return cache.get(k);
  }
  const mixed = (x, y) => x.reduce((s, [i, a]) => s + y.reduce((t, [j, b]) => t + a * b * entry(i, j), 0n),
      0n),
    K = indices.flatMap((v, k) => {
      const q = mixed(v, v);
      if (q < 0n) throw Error('negative restricted diagonal');
      return q === 0n ? [k] : [];
    }),
    V = K.map(k => {
      const v = vertices[0].map((_, a) => indices[k].reduce((s, [i, x]) => s + x * BigInt(vertices[i][a]),
          0n)),
        g = v.reduce(gcd, 0n);
      return v.map(a => {
        const b = Number(a / g);
        if (!Number.isSafeInteger(b) || BigInt(b) * g !== a) throw Error(
          'contracted physical vertex exceeds safe integer');
        return b;
      });
    }),
    contacts = [];
  for (let k = 0; k < K.length; k++)
    for (let l = 0; l < k; l++) {
      const b = mixed(indices[K[k]], indices[K[l]]);
      if (b < 0n) throw Error('negative contracted mixed term');
      if (!b) contacts.push([k, l]);
    }
  return {
    kind: 'entry',
    size: N,
    vertices: V,
    contacts,
    nonbalanced: V.flatMap((v, k) => parts(v, nb) ? [] : [k]),
    schur: {
      pivots: steps.length,
      unrestricted_directions: free.length,
      active_directions: K.map(k => ({
        free_index: free[k],
        ray_combination: indices[k].map(([i, a]) => [i, String(a)])
      }))
    }
  };
}
