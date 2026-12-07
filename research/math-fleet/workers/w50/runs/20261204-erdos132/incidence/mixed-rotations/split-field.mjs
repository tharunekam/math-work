export function splitField(m, powerLimit, requestedPrime) {
  const modulo = (x, p) => ((x % p) + p) % p;

  function primeFactors(n) {
    const factors = [];
    for (let d = 2; d * d <= n; d++)
      if (n % d === 0) {
        factors.push(d);
        while (n % d === 0) n /= d;
      }
    if (n > 1) factors.push(n);
    return factors;
  }
  let p = requestedPrime || 1 + m * Math.ceil(1000000 / m);
  if (requestedPrime && ((p - 1) % m !== 0 || primeFactors(p)[0] !== p)) throw Error('invalid split prime');
  while (primeFactors(p)[0] !== p) p += m;
  if (p * p >= Number.MAX_SAFE_INTEGER || p <= 8 * (powerLimit + 2) ** 2) throw Error('invalid arithmetic bounds');

  function pow(a, b) {
    let v = 1;
    while (b) {
      if (b % 2) v = v * a % p;
      a = a * a % p;
      b = Math.floor(b / 2);
    }
    return v;
  }
  const factors = primeFactors(m);
  let g = 0;
  for (let a = 2; !g; a++) {
    const u = pow(a, (p - 1) / m);
    if (factors.every(q => pow(u, m / q) !== 1)) g = u;
  }
  const phase = [1];
  for (let i = 1; i < m; i++) phase.push(phase[i - 1] * g % p);
  const logs = new Map(phase.map((x, j) => [x, j]));
  const U = Array.from({
    length: m
  }, (_, i) => i).filter(j => factors.every(q => j % q !== 0));
  const words = new Map(),
    diffs = new Map(),
    matches = new Map();

  function word(angles) {
    const coeff = new Map(),
      half = m / 2;
    for (const raw of angles) {
      const k = modulo(raw, m),
        i = k % half;
      coeff.set(i, (coeff.get(i) || 0) + (k < half ? 1 : -1));
    }
    const terms = [];
    for (const i of [...coeff.keys()].sort((a, b) => a - b)) {
      const v = coeff.get(i);
      for (let j = 0; j < Math.abs(v); j++) terms.push(v > 0 ? i : i + half);
    }
    const key = terms.join('.');
    if (!words.has(key)) words.set(key, {
      id: words.size,
      terms,
      values: new Map()
    });
    return words.get(key);
  }
  const zero = word([]),
    roots = phase.map((_, i) => word([i])),
    one = roots[0];

  function residue(w, k) {
    if (!w.values.has(k)) {
      let sum = 0;
      for (const j of w.terms) sum += phase[j * k % m];
      w.values.set(k, sum % p);
    }
    return w.values.get(k);
  }

  function minus(a, b) {
    const key = a.id + ',' + b.id;
    if (!diffs.has(key)) diffs.set(key, word(a.terms.concat(b.terms.map(j => j + m / 2))));
    return diffs.get(key);
  }

  function equal(a, b) {
    if (a === b) return true;
    if (a.terms.length + b.terms.length >= p) throw Error('point comparison outside norm bound');
    return U.every(k => residue(a, k) === residue(b, k));
  }

  function rootIndex(w) {
    const j = logs.get(residue(w, 1));
    return j !== undefined && equal(w, roots[j]) ? j : -1;
  }

  function proportional(a, b) {
    if (a === b) return true;
    if (2 * a.terms.length * b.terms.length >= p) throw Error('direction comparison outside norm bound');
    const key = Math.min(a.id, b.id) + ',' + Math.max(a.id, b.id);
    if (matches.has(key)) return matches.get(key);
    const left = k => residue(a, k) * residue(b, m - k) % p;
    const right = k => residue(a, m - k) * residue(b, k) % p;
    const x = left(1),
      y = right(1);
    let candidates;
    if (x && y) {
      const j = logs.get(x * pow(y, p - 2) % p);
      candidates = j === undefined ? [] : [j];
    } else candidates = x === y ? roots.map((_, j) => j) : [];
    const ok = candidates.some(j => U.every(k => left(k) === phase[(k * j) % m] * right(k) % p));
    matches.set(key, ok);
    return ok;
  }
  const buckets = new Map();
  let count = 0;

  function pointId(w) {
    const val = residue(w, 1);
    if (!buckets.has(val)) buckets.set(val, []);
    const bucket = buckets.get(val);
    for (const [x, id] of bucket)
      if (equal(x, w)) return id;
    const id = count++;
    bucket.push([w, id]);
    return id;
  }

  function normResidue(w) {
    let n = 1;
    for (const k of U) n = n * residue(w, k) % p;
    return n;
  }
  return {
    m,
    p,
    g,
    U,
    phase,
    word,
    zero,
    one,
    roots,
    residue,
    minus,
    equal,
    rootIndex,
    proportional,
    pointId,
    normResidue,
    primeFactors,
    modulo,
    pow
  };
}
