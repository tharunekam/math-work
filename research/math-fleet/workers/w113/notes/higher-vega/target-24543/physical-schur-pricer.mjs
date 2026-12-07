export function schurPortfolio({
  V,
  S,
  n,
  pol,
  physicalTerm,
  dot
}, y, limit = 16) {
  if (y.length === 0) return null;
  const N = S.length,
    gcd = (a, b) => {
      while (b)[a, b] = [b, a % b];
      return a;
    },
    perm = (i, j) => i >= j ? i * N + j : j * N + i,
    scale = 10000000000n,
    floor = (a, b) => a < 0n ? -((-a + b - 1n) / b) : a / b;
  for (const den of [100, 10000, 1000000, 10000000]) {
    let weights = y.map(([_, w]) => Math.round(w * den));
    if (weights.some(w => w <= 0)) continue;
    const g = weights.reduce(gcd);
    weights = weights.map(w => w / g);
    const W = weights.reduce((u, w) => u + w, 0),
      cost = (i, j) => {
        let sum = 0;
        for (let t = 0; t < y.length; t++) sum += weights[t] * dot(i, j, y[t][0]);
        const v = 4 * W * S[i] * S[j] - 25 * sum;
        if (!Number.isSafeInteger(v) || !Number.isSafeInteger(25 * sum)) throw Error(
          'unsafe proposed Schur integer');
        return v;
      };
    if (S.some((_, i) => cost(i, i) < 0)) continue;
    const base = (i, j) => floor(scale * BigInt(cost(i, j)), 4n * BigInt(W) * BigInt(S[i]) * BigInt(S[j])),
      diag = S.map((_, i) => base(i, i)),
      E = S.map(() => new Set()),
      cache = new Map(),
      pivots = [];
    let edges = 0,
      failed = false;
    for (let i = 0; i < N && !failed; i++)
      for (let j = 0; j < i; j++)
        if (cost(i, j) < 0) {
          const v = base(i, j);
          if (diag[i] * diag[j] < v * v || ++edges > limit * N) {
            failed = true;
            break;
          }
          E[i].add(j);
          E[j].add(i);
          cache.set(perm(i, j), v);
        } if (failed) continue;
    const negative_pairs = edges,
      active = new Set(E.flatMap((e, i) => e.size ? [i] : [])),
      get = (i, j) => i === j ? diag[i] : (cache.get(perm(i, j)) ?? base(i, j));
    while (edges && !failed) {
      let i = -1;
      for (const j of active)
        if (E[j].size && (i < 0 || E[j].size < E[i].size || E[j].size === E[i].size && diag[j] > diag[i])) i =
          j;
      if (i < 0 || diag[i] <= 0n) {
        failed = true;
        break;
      }
      const K = [...E[i]],
        v = K.map(j => get(i, j));
      for (let a = 0; a < K.length && !failed; a++)
        for (let b = 0; b <= a; b++) {
          const j = K[a],
            k = K[b],
            u = get(j, k) + floor(-v[a] * v[b], diag[i]);
          if (j === k) {
            diag[j] = u;
            if (u < 0n) {
              failed = true;
              break;
            }
          } else {
            cache.set(perm(j, k), u);
            if (u < 0n && !E[j].has(k)) {
              E[j].add(k);
              E[k].add(j);
              edges++;
            }
          }
        }
      for (const k of K) {
        E[k].delete(i);
        edges--;
      }
      E[i].clear();
      active.delete(i);
      pivots.push(i);
    }
    if (!failed) {
      const t = {
        n: N,
        terms: y.map(([k], i) => physicalTerm(pol[k], weights[i], V))
      };
      if (negative_pairs) {
        t.method = 'nonnegative-schur';
        t.negative_pairs = negative_pairs;
        t.pivots = pivots;
      }
      return t;
    }
  }
  return null;
}
