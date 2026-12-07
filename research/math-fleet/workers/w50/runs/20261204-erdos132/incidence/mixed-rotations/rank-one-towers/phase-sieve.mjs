export function towerPhaseSieve(m, exponents, cyclotomic) {
  const base = m % 4 === 0 ? 60 : 30,
    degree = m / base,
    K = cyclotomic(base);
  const {
    one,
    add,
    mul,
    sub,
    rat,
    cn,
    z
  } = K;
  const r5 = add(one, mul(cn(2), add(z(base / 5), z(-base / 5))));
  const ir3 = add(one, mul(cn(2), z(base / 3)));
  const divide4 = x => rat(x.v, 4n * x.d),
    h = divide4(add(one, mul(r5, ir3)));
  const g = base === 60 ? divide4(mul(add(one, z(base / 4)), add(r5, ir3))) : h;
  if (!K.eq(K.abs2(g), one) || base === 60 && !K.eq(mul(g, g), mul(z(base / 4), h))) throw Error('base generator');
  const powers = [one],
    norms = new Map(),
    sieve = [];
  const gcd = (a, b) => b ? gcd(b, a % b) : a;
  const D = degree * K.D,
    bound = 1n << BigInt(D);

  function numerator(j, t) {
    const r = degree / gcd(degree, j),
      a = (j * r / degree) % base,
      k = t * r,
      id = k + ',' + a;
    if (!norms.has(id)) {
      while (powers.length <= k) powers.push(mul(powers.at(-1), g));
      const v = sub(one, mul(z(a), powers[k]));
      let norm = one;
      for (const s of K.U) norm = mul(norm, K.sigma(v, s));
      if (norm.v.slice(1).some(c => c !== 0n)) throw Error('nonrational norm');
      norms.set(id, norm.v[0]);
    }
    return norms.get(id) ** BigInt(degree / r);
  }
  for (const t of [0, ...exponents]) {
    for (let j = 0; j < m; j++) {
      const x = numerator(j, t);
      if (x < 0n) throw Error('negative CM norm');
      if (x > 0n && x <= bound) sieve.push([t, j, x.toString()]);
    }
  }
  return {
    m,
    base,
    relativeDegree: degree,
    fieldDegree: D,
    rows: sieve,
    positiveExponents: [...new Set(sieve.map(x => x[0]).filter(x => x))]
  };
}
