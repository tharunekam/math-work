export function cyclotomic(N) {
  function positiveGcd(a, b) {
    if (a < 0n) a = -a;
    if (b < 0n) b = -b;
    while (b) {
      [a, b] = [b, a % b]
    }
    return a
  }

  function gcd(a, b) {
    while (b) {
      [a, b] = [b, a % b]
    }
    return Math.abs(a)
  }

  function divMonic(A, B) {
    const f = A.slice(),
      Q = Array(A.length - B.length + 1).fill(0n);
    for (let k = Q.length - 1; k >= 0; k--) {
      Q[k] = f[k + B.length - 1];
      for (let j = 0; j < B.length; j++) f[j + k] -= Q[k] * B[j]
    }
    if (f.some(a => a !== 0n)) throw Error('inexact monic division');
    return Q
  }
  const polys = {};
  for (let n = 1; n <= N; n++)
    if (N % n === 0) {
      let f = Array(n + 1).fill(0n);
      f[n] = 1n;
      f[0] = -1n;
      for (let d = 1; d < n; d++)
        if (n % d === 0) f = divMonic(f, polys[d]);
      polys[n] = f
    } const phi = polys[N],
    D = phi.length - 1,
    U = Array.from({
      length: N
    }, (_, i) => i).filter(i => gcd(i, N) === 1);

  function rat(v, d = 1n) {
    if (!d) throw Error('zero denominator');
    let g = v.reduce((a, b) => positiveGcd(a, b), d);
    if (d < 0n) g = -g;
    return {
      v: v.map(t => t / g),
      d: d / g
    }
  }

  function cn(n) {
    const v = Array(D).fill(0n);
    v[0] = BigInt(n);
    return rat(v)
  }
  const zero = cn(0),
    one = cn(1);
  const roots = [one];
  for (let i = 1; i < N; i++) {
    const prev = roots[i - 1].v,
      lead = prev[D - 1];
    roots.push(rat(Array.from({
      length: D
    }, (_, j) => (j ? prev[j - 1] : 0n) - lead * phi[j])))
  }
  const z = i => roots[(i % N + N) % N];
  const add = (a, b) => rat(a.v.map((x, i) => x * b.d + b.v[i] * a.d), a.d * b.d),
    neg = a => ({
      v: a.v.map(x => -x),
      d: a.d
    }),
    sub = (a, b) => add(a, neg(b));

  function mul(a, b) {
    let w = Array(2 * D - 1).fill(0n);
    for (let i = 0; i < D; i++)
      if (a.v[i])
        for (let j = 0; j < D; j++)
          if (b.v[j]) w[i + j] += a.v[i] * b.v[j];
    for (let k = w.length - 1; k >= D; k--) {
      let x = w[k];
      if (x)
        for (let j = 0; j < D; j++) w[k - D + j] -= x * phi[j]
    }
    return rat(w.slice(0, D), a.d * b.d)
  }

  function sigma(a, k) {
    let v = Array(D).fill(0n);
    for (let i = 0; i < D; i++)
      if (a.v[i]) {
        const r = z(i * k).v;
        for (let j = 0; j < D; j++) v[j] += a.v[i] * r[j]
      } return rat(v, a.d)
  }
  const eq = (a, b) => a.d === b.d && a.v.every((v, i) => v === b.v[i]);

  function inv(a) {
    if (eq(a, zero)) throw Error('inverse zero');
    let cof = one;
    for (const k of U)
      if (k !== 1) cof = mul(cof, sigma(a, k));
    const norm = mul(a, cof);
    if (norm.v.slice(1).some(x => x !== 0n)) throw Error('norm is not rational');
    return rat(cof.v.map(x => x * norm.d), cof.d * norm.v[0])
  }
  const div = (a, b) => mul(a, inv(b)),
    abs2 = a => mul(a, sigma(a, -1));
  const key = a => a.v.join('_') + '/' + a.d;
  const rootKeys = new Set(roots.map(key));
  return {
    N,
    D,
    U,
    z,
    one,
    zero,
    cn,
    rat,
    add,
    neg,
    sub,
    mul,
    sigma,
    inv,
    div,
    eq,
    abs2,
    key,
    rootKeys
  }
}
