// Exact independent replay for the bounded-difference symmetric-pair certificate.
// Only the continued fractions and unbounded square tests need BigInt. The
// modular factors never exceed 2*(last+1), and partial CRT products are <last².
const mod = (value, modulus) => ((value % modulus) + modulus) % modulus;

function floorDivide(numerator, denominator) {
  const quotient = numerator / denominator;
  const adjust = numerator % denominator !== 0n && (numerator < 0n) !== (denominator < 0n);
  return adjust ? quotient - 1n : quotient;
}

function integerSqrt(n) {
  if (n < 2n) return n;
  let upper = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  while (true) {
    const next = (upper + n / upper) / 2n;
    if (next >= upper) return upper;
    upper = next;
  }
}

function factor(n) {
  const factors = new Map();
  for (let p = 2; p*p <= n; p += p === 2 ? 1 : 2) {
    while (n % p === 0) {
      n /= p;
      factors.set(p, 1 + (factors.get(p) || 0));
    }
  }
  if (n > 1) factors.set(n, 1);
  return factors;
}

function inverse(value, modulus) {
  let a = value, b = modulus, x = 1, y = 0;
  while (b) {
    const q = Math.floor(a / b);
    [a, b] = [b, a - q*b];
    [x, y] = [y, x - q*y];
  }
  if (a !== 1) throw new Error("Non-coprime modular inverse");
  return mod(x, modulus);
}

function powerMod(base, exponent, modulus) {
  let value = 1;
  while (exponent) {
    if (exponent % 2) value = value * base % modulus;
    base = base * base % modulus;
    exponent = Math.floor(exponent/2);
  }
  return value;
}

function primeSquareRoot(value, p) {
  value %= p;
  if (powerMod(value, (p-1)/2, p) !== 1) return -1;
  if (p%4 === 3) return powerMod(value, (p+1)/4, p);
  let odd = p-1, s = 0;
  while (odd % 2 === 0) { s++; odd /= 2; }
  let z = 2;
  while (powerMod(z, (p-1)/2, p) === 1) z++;
  let c = powerMod(z, odd, p);
  let x = powerMod(value, (odd+1)/2, p);
  let v = powerMod(value, odd, p);
  while (v !== 1) {
    let i = 0, u = v;
    while (u !== 1) { u = u*u % p; i++; }
    const b = powerMod(c, 2**(s-i-1), p);
    x = x*b % p;
    c = b*b % p;
    v = v*c % p;
    s = i;
  }
  return x;
}

function rootsPrimePower(t, p, exponent) {
  const modulus = p**exponent;
  if (p === 2) {
    let roots = [t%2];
    for (let v = 2; v < modulus; v *= 2) {
      roots = roots.flatMap(x => [x, x+v]).filter(x => mod(x*x-t, 2*v) === 0);
    }
    return roots;
  }
  if (t % p === 0) throw new Error("Unexpected common odd prime");
  let r = primeSquareRoot(t, p);
  if (r < 0) return [];
  const d = inverse(2*r % p, p);
  for (let v = p; v < modulus; v *= p) r += v * mod(mod((t-r*r)/v, p)*d, p);
  return [r, modulus-r];
}

function rootsMod(t, factors) {
  let roots = [0], modulus = 1;
  for (const [p,e] of factors) {
    if (e === 0) continue;
    const q = p**e, local = rootsPrimePower(t,p,e);
    const d = inverse(modulus%q, q);
    roots = roots.flatMap(r => local.map(s => r + modulus * mod(mod(s-r,q)*d,q)));
    modulus *= q;
  }
  return roots;
}

function divisors(factors) {
  let result = [1];
  for (const [p,e] of factors) {
    result = result.flatMap(v => Array.from({length:e+1}, (_,j) => v*p**j));
  }
  return result;
}

function normAbscissae(t, norm, factors, maximum) {
  const result = new Set();
  if (t === 1) {
    for (const small of divisors(factors)) {
      const large = norm/small;
      if (small >= large || (small+large)%2) continue;
      const m = BigInt((small+large)/2);
      if (m <= maximum) result.add(m);
    }
    return result;
  }
  let squareFactors = [[1, []]];
  for (const [p,e] of factors) {
    squareFactors = squareFactors.flatMap(([g, parts]) =>
      Array.from({length:1+Math.floor(e/2)}, (_,j) => [g*p**j, [...parts, [p,e-2*j]]]));
  }
  const radicand = BigInt(t), sqrtFloor = integerSqrt(radicand);
  for (const [g,parts] of squareFactors) {
    const scale = BigInt(g), N = BigInt(norm/(g*g));
    for (const root of rootsMod(t, parts)) {
      const r = BigInt(root);
      let P = -r, Q = N, previousNum = 0n, num = 1n, previousDen = 1n, den = 0n;
      while (true) {
        const quotient = floorDivide(P + sqrtFloor + (Q<0n ? 1n : 0n), Q);
        [previousNum, num] = [num, quotient*num + previousNum];
        [previousDen, den] = [den, quotient*den + previousDen];
        if (scale*den > maximum) break;
        const u = r*den + N*num, m = scale*u;
        if (m>0n && m<=maximum && u*u-radicand*den*den === N) result.add(m);
        P = quotient*Q - P;
        Q = (radicand-P*P)/Q;
      }
    }
  }
  return result;
}

function verify(first, last) {
  let branches = 0, norms = 0, exact = 0, largest = 0n;
  const hits = [];
  for (let k = Math.max(2,first); k <= last; k++) {
    const K = BigInt(k), norm = k*k-1, factors = factor(k-1);
    for (const [p,e] of factor(k+1)) factors.set(p, e+(factors.get(p)||0));
    const maximum = (3n*K**4n + 10n*K*K + 6n)/4n;
    const radicands = [1];
    for (const p of factor(k).keys()) {
      if (p%4 === 1) radicands.push(...radicands.map(t => t*p));
    }
    if (k%2) radicands.push(...radicands.map(t => 2*t));
    for (const t of radicands) {
      branches++;
      for (const m of normAbscissae(t, norm, factors, maximum)) {
        norms++;
        if (m <= K) continue;
        exact++;
        const X = m*m-BigInt(norm), rhs = BigInt(t)*(X*X+4n*K*K);
        const root = integerSqrt(rhs);
        if (root*root === rhs) hits.push([String(m-K),String(m+K)]);
        if (m > largest) largest = m;
      }
    }
  }
  return {first,last,branches,norms,exact,hits,largest:String(largest)};
}

const [first,last] = process.argv.slice(2).map(Number);
if (!(Number.isInteger(first) && Number.isInteger(last) && first>=1 && first<=last && last<=100000)) {
  throw new Error("Pass two inclusive half-gap endpoints between 1 and 100000");
}
for (let start = first; start <= last; start += 500) {
  console.log(JSON.stringify(verify(start, Math.min(start+499,last))));
}
