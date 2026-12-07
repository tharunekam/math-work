import {cyclotomic} from '../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs';

function coreStars(M, cyclotomic, limit) {
  const K = cyclotomic(M),
    z = K.z,
    one = K.one,
    zero = K.zero,
    memo = new Map();
  const phases = Array.from({
    length: M
  }, (_, i) => z(i));
  const slot = new Map(phases.map((w, i) => [K.key(w), i]));

  function gcd(a, b) {
    while (b) {
      [a, b] = [b, a % b]
    }
    return a
  }

  function primePower(h) {
    for (let p = 2; p <= h; p++) {
      if (h % p === 0) {
        while (h % p === 0) h /= p;
        return h === 1
      }
    }
    return false
  }

  function near(d) {
    const u = (d % M + M) % M,
      f = Math.min(u, M - u);
    return f > 0 && 6 * f <= M && !primePower(M / gcd(f, M))
  }
  const scale = 10000000000000n;

  function atanInv(k) {
    let lo = 0n,
      hi = 0n,
      pow = k;
    for (let j = 0; j < 28; j++) {
      const d = BigInt(2 * j + 1) * pow,
        q = scale / d;
      if (j % 2) {
        lo -= q + 1n;
        hi -= q
      } else {
        lo += q;
        hi += q + 1n
      }
      pow *= k * k
    }
    return [lo - 1n, hi + 1n]
  }
  const f = atanInv(5n),
    g = atanInv(239n),
    pi = (16n * (f[0] + f[1]) - 4n * (g[0] + g[1])) / 2n;

  function cosine(i) {
    const k = Math.min(i, M - i),
      same = 4 * k <= M;
    const x = pi * BigInt(same ? 2 * k : M - 2 * k) / BigInt(M);
    let term = scale,
      t = scale;
    for (let j = 1; j <= 16; j++) {
      term = term * x * x / (scale * scale * BigInt(2 * j * (2 * j - 1)));
      t += j % 2 ? -term : term
    }
    return same ? t : -t
  }
  const cos = Array.from({
    length: K.D
  }, (_, i) => cosine(i));

  function unitTooLong(w) {
    const q = K.sub(K.abs2(w), one);
    if (K.eq(q, zero)) return false;
    let y = 0n,
      err = 0n;
    for (let j = 0; j < q.v.length; j++) {
      y += cos[j] * q.v[j];
      err += 2048n * (q.v[j] < 0n ? -q.v[j] : q.v[j])
    }
    if (y > err) return true;
    if (y < -err) return false;
    throw Error('ambiguous nonzero sign')
  }

  function datum(w) {
    const id = K.key(w);
    if (memo.has(id)) return memo.get(id);
    let norm = one;
    for (const k of K.U) norm = K.mul(norm, K.sigma(w, k));
    if (norm.d !== 1n || norm.v.slice(1).some(v => v !== 0n) || norm.v[0] === 0n) throw Error('norm');
    let result = '';
    if (norm.v[0] === 1n) {
      if (unitTooLong(w)) result = 'forbidden'
    } else {
      const rot = K.div(w, K.sigma(w, -1));
      if (K.rootKeys.has(K.key(rot))) result = 'forbidden';
      else result = phases.map(a => K.key(K.mul(a, rot))).sort()[0]
    }
    memo.set(id, result);
    memo.set(K.key(K.neg(w)), result);
    return result
  }

  function compatible(points) {
    let angle = '';
    for (let i = 0; i < points.length; i++)
      for (let j = 0; j < i; j++) {
        const info = datum(K.sub(points[i], points[j]));
        if (info === 'forbidden' || (angle && info && angle !== info)) return false;
        if (info) angle = info
      }
    return true
  }
  const cases = [],
    seenStar = new Set();

  function inspect(S) {
    const reflected = S.map(i => S.at(-1) - i).reverse();
    const key = [S.join(','), reflected.join(',')].sort()[0];
    if (seenStar.has(key)) return;
    seenStar.add(key);
    let nodes = 0,
      maximum = 0,
      closed = 0,
      open = 0;
    const sample = [];
    const revisit = new Set();

    function grow(A) {
      const key = A.map(K.key).sort().join('|');
      if (revisit.has(key)) return;
      revisit.add(key);
      nodes++;
      maximum = Math.max(maximum, A.length);
      let choices = null;
      for (let j = 0; j < A.length; j++) {
        const moves = [];
        for (let k = 0; k < A.length; k++)
          if (j !== k) {
            const delta = K.sub(A[k], A[j]);
            const angle = slot.get(K.key(delta));
            if (angle !== undefined) moves.push(angle)
          }
        if (moves.length >= 2) continue;
        if (moves.length !== 1) throw Error('isolated');
        const next = [];
        for (let i = 0; i < M; i++)
          if (near(i - moves[0])) {
            const z0 = K.add(A[j], z(i));
            if (!A.some(x => K.eq(x, z0)) && compatible([...A, z0])) next.push(z0)
          }
        if (!next.length) return;
        if (choices === null || next.length < choices.length) choices = next;
      }
      if (choices === null) {
        closed++;
        if (sample.length < 2) sample.push({
          closed: true,
          sites: A.map(w => w.v.map(Number))
        });
        return
      }
      if (A.length >= limit) {
        open++;
        if (sample.length < 2) sample.push({
          open: true,
          sites: A.map(w => w.v.map(Number))
        });
        return
      }
      for (const w of choices) grow([...A, w]);
    }
    grow([zero, ...S.map(z)]);
    cases.push({
      S,
      nodes,
      maximum,
      closed,
      open,
      sample
    });
  }
  for (let i = 1; 6 * i < M; i++)
    for (let j = i + 1; 6 * j <= M; j++)
      if (near(i) && near(j) && near(j - i)) inspect([0, i, j]);
  return {
    M,
    limit,
    cases,
    nodes: cases.reduce((n, x) => n + x.nodes, 0),
    unresolved: cases.filter(x => x.closed || x.open).map(x => [x.S, x.closed, x.open])
  };
}

const orders=[12,20,24,28,30,36,40,42,44,48,52,56,60,68,70,72,76,80,84,88,90,96];
console.log(JSON.stringify(orders.map(m => coreStars(m, cyclotomic, 11)), null, 2));
