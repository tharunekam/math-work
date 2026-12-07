export function fastStars(M, limit, splitField, makeSupport) {
  const S = splitField(M, limit),
    {
      roots,
      one,
      zero,
      minus,
      equal,
      proportional,
      pointId,
      residue,
      word
    } = S;
  const near = roots.map((_, i) => {
    const absolute = Math.min(i, M - i);
    if (!absolute || 6 * absolute > M) return false;
    let a = M,
      b = i;
    while (b)[a, b] = [b, a % b];
    return S.primeFactors(M / a).length > 1;
  });
  const scale = 10000000000000n;

  function atan(k) {
    let lo = 0n,
      hi = 0n,
      pow = k;
    for (let j = 0; j < 28; j++) {
      const q = scale / (BigInt(2 * j + 1) * pow);
      if (j % 2) {
        lo -= q + 1n;
        hi -= q;
      } else {
        lo += q;
        hi += q + 1n;
      }
      pow *= k * k;
    }
    return [lo - 1n, hi + 1n];
  }
  const aa = atan(5n),
    bb = atan(239n),
    pi = (16n * (aa[0] + aa[1]) - 4n * (bb[0] + bb[1])) / 2n;
  const cosine = roots.map((_, i) => {
    const t = Math.min(i, M - i),
      same = 4 * t <= M,
      x = pi * BigInt(same ? 2 * t : M - 2 * t) / BigInt(M);
    let term = scale,
      sum = scale;
    for (let j = 1; j <= 16; j++) {
      term = term * x * x / (scale * scale * BigInt(2 * j * (2 * j - 1)));
      sum += j % 2 ? -term : term;
    }
    return same ? sum : -sum;
  });

  function long(w) {
    let sum = -scale;
    for (const i of w.terms)
      for (const j of w.terms) sum += cosine[(i - j + M) % M];
    const err = 2048n * BigInt(w.terms.length ** 2);
    if (sum > err) return true;
    if (sum < -err) return false;
    if (w.terms.length ** 2 + 1 >= S.p) throw Error('squared norm outside comparison bound');
    if (S.U.every(k => residue(w, k) * residue(w, M - k) % S.p === 1)) return false;
    throw Error('unresolved nonzero cosine sign');
  }
  const counters = {
      outside: 0,
      forbidden: 0,
      admissible: 0
    },
    data = new Map();
  const supported = makeSupport ? makeSupport(S, limit, counters) : proportional;

  function datum(w) {
    if (data.has(w.id)) return data.get(w.id);
    let info;
    if (!supported(w, one)) {
      info = w;
      counters.outside++;
    } else if (!proportional(w, one) || S.normResidue(w) !== 1 || long(w)) {
      info = false;
      counters.forbidden++;
    } else {
      info = true;
      counters.admissible++;
    }
    data.set(w.id, info);
    return info;
  }

  function extend(A, w, initial) {
    let coset = initial;
    for (const v of A) {
      if (equal(w, v)) return false;
      const info = datum(minus(w, v));
      if (info === false) return false;
      if (info !== true) {
        if (coset && !supported(coset, info)) return false;
        coset = info;
      }
    }
    return {
      coset
    };
  }
  const cases = [];

  function inspect(star) {
    const row = {
        S: star,
        nodes: 0,
        maximum: 0,
        closed: 0,
        open: 0,
        sample: []
      },
      seen = new Set();

    function grow(A, coset) {
      const key = A.map(pointId).sort((a, b) => a - b).join(',');
      if (seen.has(key)) return;
      seen.add(key);
      row.nodes++;
      row.maximum = Math.max(row.maximum, A.length);
      let best = null;
      for (const w of A) {
        const dirs = [];
        for (const v of A)
          if (w !== v) {
            const j = S.rootIndex(minus(v, w));
            if (j >= 0) dirs.push(j);
          }
        if (dirs.length >= 2) continue;
        if (dirs.length !== 1) throw Error('isolated chart vertex');
        const candidates = [];
        for (let j = 0; j < M; j++)
          if (near[(j - dirs[0] + M) % M]) {
            const a = word([...w.terms, j]),
              test = extend(A, a, coset);
            if (test) candidates.push([a, test.coset]);
          }
        if (!candidates.length) return;
        if (best === null || candidates.length < best.length) best = candidates;
      }
      if (best === null || A.length >= limit) {
        if (best === null) row.closed++;
        else row.open++;
        if (row.sample.length < 2) row.sample.push(A.map(x => x.terms));
        return;
      }
      for (const [w, c] of best) grow([...A, w], c);
    }
    const A = [zero];
    let coset = null;
    for (const j of star) {
      const t = extend(A, roots[j], coset);
      if (!t) {
        cases.push(row);
        return;
      }
      coset = t.coset;
      A.push(roots[j]);
    }
    grow(A, coset);
    cases.push(row);
  }
  for (let i = 1; 6 * i < M; i++)
    for (let j = i + 1; 6 * j <= M; j++)
      if (i <= j - i && near[i] && near[j] && near[j - i]) inspect([0, i, j]);
  return {
    M,
    limit,
    p: S.p,
    primitiveRoot: S.g,
    stars: cases.length,
    nodes: cases.reduce((s, x) => s + x.nodes, 0),
    maximum: Math.max(0, ...cases.map(x => x.maximum)),
    unresolved: cases.filter(x => x.open || x.closed),
    counters
  };
}
