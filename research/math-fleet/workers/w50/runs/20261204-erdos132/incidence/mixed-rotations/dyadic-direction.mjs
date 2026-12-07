export function dyadicSupport(S, limit, counters) {
  const {
    m,
    U,
    primeFactors,
    modulo: mod
  } = S, D = U.length;
  const divisors = [];
  for (let i = 1; i <= m; i++)
    if (m % i === 0) divisors.push(i);
  const cyclotomics = new Map();
  for (const d of divisors) {
    let a = Array(d + 1).fill(0);
    a[0] = -1;
    a[d] = 1;
    for (const t of divisors) {
      if (t === d) break;
      if (d % t) continue;
      const b = cyclotomics.get(t),
        q = Array(a.length - b.length + 1).fill(0);
      for (let i = q.length - 1; i >= 0; i--) {
        const c = a[i + b.length - 1];
        q[i] = c;
        for (let j = 0; j < b.length; j++) a[i + j] -= c * b[j];
      }
      if (a.some(x => x)) throw Error('cyclotomic polynomial division');
      a = q;
    }
    cyclotomics.set(d, a);
  }
  const F = cyclotomics.get(m),
    nz = F.map((a, i) => [i, a]).filter(([i, a]) => a && i < D);
  if (F.length !== D + 1) throw Error('cyclotomic degree');
  let C = 1,
    basis = Array(D).fill(0);
  basis[0] = 1;
  for (let k = 0; k < m; k++) {
    for (const x of basis) C = Math.max(C, Math.abs(x));
    const a = basis[D - 1];
    basis = [0, ...basis.slice(0, -1)];
    for (const [j, c] of nz) basis[j] -= c * a;
  }
  if (C >= 10000000 || basis[0] !== 1 || basis.slice(1).some(x => x)) throw Error('cyclotomic root basis bound');
  let odd = m,
    ram = 1;
  while (odd % 2 === 0) {
    odd /= 2;
    ram *= 2;
  }
  ram = Math.max(1, ram / 2);
  let f = 1;
  if (odd > 1) {
    let a = 2 % odd;
    while (a !== 1) {
      a = a * 2 % odd;
      f++;
    }
  }
  const primesOverTwo = D / (f * ram);
  if (!Number.isInteger(primesOverTwo)) throw Error('dyadic inertia');
  const coprime = new Map();
  let phiBits = 0n;
  for (let i = 0; i < F.length; i++)
    if (F[i] % 2) phiBits ^= 1n << BigInt(i);
  const degree = a => a === 0n ? -1 : a.toString(2).length - 1;

  function normOdd(w) {
    if (coprime.has(w.id)) return coprime.get(w.id);
    let a = 0n,
      b = phiBits;
    for (const i of w.terms) a ^= 1n << BigInt(i);
    while (b) {
      const db = degree(b);
      let da = degree(a);
      while (da >= db) {
        a ^= b << BigInt(da - db);
        da = degree(a);
      } [a, b] = [b, a];
    }
    const result = a === 1n;
    coprime.set(w.id, result);
    return result;
  }

  function power(a, n, p) {
    let r = 1;
    while (n) {
      if (n % 2) r = r * a % p;
      a = a * a % p;
      n = Math.floor(n / 2);
    }
    return r;
  }

  function split(p, g) {
    const powers = [1];
    for (let j = 1; j < m; j++) powers.push(powers[j - 1] * g % p);
    const cache = new Map();
    let matrix = null;

    function vector(w) {
      if (!cache.has(w.id)) cache.set(w.id, U.map(k => w.terms.reduce((sum, j) => sum + powers[j * k % m], 0) % p));
      return cache.get(w.id);
    }

    function interpolate() {
      if (matrix) return matrix;
      matrix = Array.from({
        length: D
      }, () => Array(D));
      for (let l = 0; l < D; l++) {
        const x = powers[U[l]];
        let val = 0,
          q = 1;
        for (let j = D - 1; j >= 0; j--) {
          matrix[j][l] = q;
          val = (val * x + q) % p;
          q = mod(F[j] + x * q, p);
        }
        const inv = power(val, p - 2, p);
        if (!inv) throw Error('inseparable interpolation');
        for (let j = 0; j < D; j++) matrix[j][l] = matrix[j][l] * inv % p;
      }
      return matrix;
    }
    return {
      p,
      powers,
      vector,
      interpolate
    };
  }
  const fields = [split(S.p, S.g)],
    fm = primeFactors(m);

  function field(idx) {
    while (fields.length <= idx) {
      let p = fields.at(-1).p + m;
      while (primeFactors(p)[0] !== p) p += m;
      if (p * p >= Number.MAX_SAFE_INTEGER) throw Error('unsafe interpolation prime');
      let g = 0;
      for (let a = 2; !g; a++) {
        const u = power(a, (p - 1) / m, p);
        if (fm.every(t => power(u, m / t, p) !== 1)) g = u;
      }
      fields.push(split(p, g));
    }
    return fields[idx];
  }

  function identity(A, B, w, v) {
    const q = Array(m).fill(0n);
    for (const i of w.terms)
      for (const j of v.terms) {
        const shift = mod(j - i, m);
        for (let k = 0; k < D; k++) q[(k + shift) % m] += A[k];
        q[mod(i - j, m)] -= B;
      }
    for (let i = m - 1; i >= D; i--)
      if (q[i]) {
        const c = q[i];
        q[i] = 0n;
        for (const [j, a] of nz) q[i - D + j] -= BigInt(a) * c;
      }
    return q.every(x => x === 0n);
  }
  const seen = new Map();

  function supported(w, v) {
    if (S.proportional(w, v)) return true;
    const key = Math.min(w.id, v.id) + ',' + Math.max(w.id, v.id);
    if (seen.has(key)) return seen.get(key);
    const left = normOdd(w),
      right = normOdd(v);
    if (left && right) {
      seen.set(key, false);
      return false;
    }
    const L = BigInt((left ? 1 : w.terms.length) * (right ? 1 : v.terms.length));
    const upper = L ** BigInt(primesOverTwo);
    const B = upper <= 1n ? 1n : (1n << BigInt((upper - 1n).toString(2).length));
    const traceBound = BigInt(D) * B,
      coefficientBound = traceBound * BigInt(C);
    let product = 1n;
    const lift = Array(D).fill(0n);
    for (let i = 0; product <= 2n * coefficientBound; i++) {
      const {
        p,
        powers,
        vector,
        interpolate
      } = field(i), pb = BigInt(p), a = vector(w), b = vector(v);
      if (a.includes(0) || b.includes(0)) continue;
      const inverses = new Map();

      function inv(x) {
        if (!inverses.has(x)) inverses.set(x, power(x, p - 2, p));
        return inverses.get(x);
      }
      const scale = Number(B % pb);
      const y = a.map((x, k) => (((scale * x % p) * b[D - 1 - k] % p) * inv((a[D - 1 - k] * b[k]) % p)) % p);
      if (pb > 2n * traceBound)
        for (let j = 0; j < Math.min(D, 12); j++) {
          let tr = 0;
          for (let k = 0; k < D; k++) tr = (tr + y[k] * powers[j * U[k] % m]) % p;
          if (BigInt(Math.min(tr, p - tr)) > traceBound) {
            seen.set(key, false);
            return false;
          }
        }
      const mat = interpolate(),
        crt = power(Number(product % pb), p - 2, p);
      for (let j = 0; j < D; j++) {
        let val = 0;
        for (let k = 0; k < D; k++) val = (val + mat[j][k] * y[k]) % p;
        lift[j] += product * BigInt(mod((val - Number(lift[j] % pb)) * crt, p));
      }
      product *= pb;
    }
    const A = lift.map(z => 2n * z > product ? z - product : z);
    const ok = A.every(z => z >= -coefficientBound && z <= coefficientBound) && identity(A, B, w, v);
    if (ok) counters.dyadicNonroots = (counters.dyadicNonroots || 0) + 1;
    seen.set(key, ok);
    return ok;
  }
  return supported;
}
