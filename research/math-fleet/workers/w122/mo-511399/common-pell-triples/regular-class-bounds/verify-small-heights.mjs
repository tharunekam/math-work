function primesThrough(limit) {
  const primes = [];
  for (let p = 3; p <= limit; p += 2) {
    if (primes.every(q => q * q > p || p % q !== 0)) primes.push(p);
  }
  return primes;
}

function testBaseParameter(h, bound) {
  const H = h * h, j = -(h + 1) / 2;
  let candidates = [];
  for (let s = 1 - bound; s < bound; s++) {
    if (s !== 0 && s !== j && s !== j + 1) candidates.push(s);
  }
  const count = candidates.length, stages = [];
  for (const p of primesThrough(997)) {
    const mod = x => (x % p + p) % p;
    const power = (x, exponent) => {
      let value = 1;
      for (; exponent; exponent >>= 1, x = x * x % p) {
        if (exponent & 1) value = value * x % p;
      }
      return value;
    };
    const v = H % p, A = mod(4 * (v + 1)), E = mod(v * v - v - 1);
    const g = mod((h % p) * (v - 1)), a = g * A % p;
    if (!a) continue;
    const N = mod(1 + 2 * v * E), b = mod(g * E);
    const period = [];
    let prev = 1, next = mod(N + a);
    do {
      period.push(prev);
      [prev, next] = [next, mod(2 * N * next - prev)];
      if (period.length > p * p) throw Error('Invalid recurrence period');
    } while (prev !== 1 || next !== mod(N + a));
    const orbit = s => period[(s % period.length + period.length) % period.length];
    const invA = power(A, p - 2), inva = power(a, p - 2);
    const P = orbit(j), P1 = orbit(j + 1);
    const Q = mod((P1 - N * P) * inva);
    const u = mod((P * P - 1) * inva), w = mod(N * u + P * Q);
    const C = mod((a + b + 2 * (N + 1) * w) * power(g, p - 2));
    const passes = s => power(mod(1 + C * mod((orbit(s) ** 2 - 1) * invA)), (p - 1) / 2) !== p - 1;
    if (![0, j, j + 1].every(passes)) throw Error('Known input rejected');
    candidates = candidates.filter(passes);
    stages.push({prime: p, remaining: candidates.length});
    if (!candidates.length) break;
  }
  if (candidates.length) throw Error('Surviving offsets: ' + candidates);
  return {h, bound, count, stages};
}

const result = [testBaseParameter(9, 2750), testBaseParameter(11, 1428)];
console.log(JSON.stringify(result, null, 2));
