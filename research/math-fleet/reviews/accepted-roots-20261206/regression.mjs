function ensure(condition, message) {
  if (!condition) throw new Error(message);
}

function prime(value) {
  if (value < 2) return false;
  for (let d = 2; d * d <= value; d++) if (value % d === 0) return false;
  return true;
}

function primeCircle(n) {
  const count = 2 * n;
  const labels = Array.from({ length: count }, (_, i) => i + 1);
  const neighbors = labels.map(a => labels.filter(b => a !== b && prime(a + b)));
  const taken = new Set([1]);
  const circle = [1];
  function extend() {
    const last = circle.at(-1);
    if (circle.length === count) return prime(last + 1);
    const options = neighbors[last - 1].filter(v => !taken.has(v));
    const degree = v => neighbors[v - 1].filter(w => !taken.has(w)).length;
    options.sort((a, b) => degree(a) - degree(b) || a - b);
    for (const v of options) {
      if (circle.length === count - 1 && !prime(1 + v)) continue;
      taken.add(v);
      circle.push(v);
      if (extend()) return true;
      taken.delete(v);
      circle.pop();
    }
    return false;
  }
  ensure(extend(), "Missing circle for n=" + n);
  ensure(circle.length === count && new Set(circle).size === count &&
    labels.every(v => circle.includes(v)), "Invalid permutation");
  ensure(circle.every((v, i) => prime(v + circle[(i + 1) % count])), "Cycle edge");
  return circle;
}

// Pack exponent vectors as base-(totalDegree+1) integers. Each intermediate
// product has total degree at most totalDegree, so addition has no digit carry.
function coefficientCheck(n) {
  const exponent = 2 * n - 2;
  const base = n * exponent + 1;
  const one = new Map([[0, 1n]]);
  function addTo(p, key, amount) {
    p.set(key, (p.get(key) ?? 0n) + amount);
  }
  function product(p, q) {
    const out = new Map();
    for (const [i, a] of p) for (const [j, b] of q) addTo(out, i + j, a * b);
    return out;
  }
  function power(p, k) {
    let out = one;
    for (let i = 0; i < k; i++) out = product(out, p);
    return out;
  }
  const prefixes = Array.from({ length: n }, (_, k) =>
    new Map(Array.from({ length: k + 1 }, (_, i) => [base ** i, 1n])));
  const sum = new Map();
  let right = one;
  for (const [k, x] of prefixes.entries()) {
    for (const [key, value] of power(x, n)) addTo(sum, key, value);
    const factor = power(x, exponent);
    const others = prefixes.filter((_, j) => k !== j).reduce(product, one);
    for (const [key, value] of product(others, others)) addTo(factor, key, value);
    right = product(right, factor);
  }
  const left = power(sum, exponent);
  const multiplier = BigInt(n) ** BigInt(exponent);
  const coefficients = [...new Set([...left.keys(), ...right.keys()])].map(key =>
    (1n << BigInt(n)) * (left.get(key) ?? 0n) - multiplier * (right.get(key) ?? 0n));
  ensure(coefficients.every(v => v >= 0n), "Negative coefficient");
  return { n, degree: n * exponent, positive: coefficients.filter(v => v > 0n).length,
    zeroWithinSupportUnion: coefficients.filter(v => v === 0n).length };
}

function factorSets(product, size, lower = 1) {
  if (size === 1) return product >= lower ? [[product]] : [];
  const out = [];
  for (let d = lower; d ** size <= product; d++) {
    if (product % d) continue;
    for (const rest of factorSets(product / d, size - 1, d + 1)) out.push([d, ...rest]);
  }
  return out;
}

function squareMinima(n, bound) {
  let a, b, pair, squareFactors;
  for (let m = 1; m <= bound && (!a || !b); m++) {
    if (!a) {
      const sets = factorSets(m, n);
      for (let i = 0; i < sets.length && !a; i++) {
        const other = sets.slice(i + 1).find(s => s.every(v => !sets[i].includes(v)));
        if (other) { a = m; pair = [sets[i], other]; }
      }
    }
    if (!b) {
      const options = factorSets(m * m, 2 * n);
      if (options.length) { b = m; [squareFactors] = options; }
    }
  }
  ensure(a === bound && b === bound, "Minima at order " + n);
  return { n, a, b, pair, squareFactors };
}

function truncatedProduct(a, b, degree) {
  const out = Array(degree + 1).fill(0n);
  for (let i = 0; i < a.length && i <= degree; i++)
    for (let j = 0; j < b.length && i + j <= degree; j++) out[i + j] += a[i] * b[j];
  return out;
}
function powerCoefficient(a, exponent, degree) {
  let factor = a.slice(), result = [1n];
  while (exponent) {
    if (exponent % 2) result = truncatedProduct(result, factor, degree);
    exponent = Math.floor(exponent / 2);
    if (exponent) factor = truncatedProduct(factor, factor, degree);
  }
  return result[degree] ?? 0n;
}
function seriesCoefficients(last) {
  const a = [1n], oddIndices = [];
  let factorial = 1n;
  for (let k = 1; k <= last; k++) {
    const n = k + 1, exponent = n * n;
    factorial *= BigInt(n);
    const rhs = factorial * factorial;
    const missing = rhs - powerCoefficient(a, exponent, k);
    ensure(missing % BigInt(exponent) === 0n, "Integral coefficient");
    const value = missing / BigInt(exponent);
    a.push(value);
    ensure(value >= 0n && powerCoefficient(a, exponent, k) === rhs, "Series equation");
    const half = BigInt((k - 1) >> 1);
    const predicted = k % 2 === 1 && (half & (half >> 1n)) === 0n;
    ensure((value % 2n === 1n) === predicted, "Parity at " + k);
    if (predicted) oddIndices.push(k);
  }
  ensure(a.slice(0, 6).join(",") === "1,1,0,1,46,1723", "Sequence offset");
  return { last, first: a.slice(0, 10).map(String), lastValue: String(a.at(-1)), oddIndices };
}

// Ordinary univariate integer polynomials with coefficients in ascending order.
function trim(p) {
  while (p.length && p.at(-1) === 0n) p.pop();
  return p;
}
function add(p, q) {
  return trim(Array.from({ length: Math.max(p.length, q.length) },
    (_, i) => (p[i] ?? 0n) + (q[i] ?? 0n)));
}
function scale(p, c) { return trim(p.map(a => c * a)); }
function multiply(p, q) {
  if (!p.length || !q.length) return [];
  return trim(truncatedProduct(p, q, p.length + q.length - 2));
}
function derivative(p) { return trim(p.slice(1).map((a, i) => BigInt(i + 1) * a)); }
function gcdInt(a, b) {
  for (; b !== 0n; [a, b] = [b, a % b]) {}
  return a < 0n ? -a : a;
}
function primitive(p) {
  if (!p.length) return [];
  const content = p.reduce(gcdInt, 0n) * (p.at(-1) < 0n ? -1n : 1n);
  return p.map(c => c / content);
}
function gcdPolynomial(p, q) {
  let a = primitive(p), b = primitive(q);
  while (b.length) {
    while (a.length >= b.length) {
      const shift = Array(a.length - b.length).fill(0n);
      // A pseudo-division step, followed by cancellation of the integer content.
      a = primitive(add(scale(a, b.at(-1)), [...shift, ...scale(b, -a.at(-1))]));
    }
    [a, b] = [b, a];
  }
  return a;
}
function mobiusCase(x, y) {
  const count = BigInt(x.length);
  const sum = v => v.reduce((a, b) => a + b, 0n);
  const dot = (a, b) => sum(a.map((v, i) => v * b[i]));
  const factors = x.map(v => [v, -1n]);
  const denominator = factors.reduce(multiply, [1n]);
  const q = factors.map((_, i) => factors.filter((_, j) => i !== j).reduce(multiply, [1n]));
  const qSum = q.reduce(add, []);
  const h = q.map(v => add(scale(v, count), scale(qSum, -1n)));
  const norm = h.map(v => multiply(v, v)).reduce(add, []);
  const cov = h.map((v, i) => scale(v, y[i])).reduce(add, []);
  const critical = primitive(add(scale(multiply(derivative(cov), norm), 2n),
    scale(multiply(cov, derivative(norm)), -1n)));
  const gcdDegree = (a, b) => gcdPolynomial(a, b).length - 1;
  const gcdDegrees = {
    repeatedCriticalRoots: gcdDegree(critical, derivative(critical)),
    pole: gcdDegree(critical, denominator), zeroSlope: gcdDegree(critical, cov),
    singularNormalEquations: gcdDegree(critical, norm), simultaneousZero: gcdDegree(norm, cov)
  };
  ensure(critical.length - 1 === 3 * x.length - 8, "Eliminant degree");
  ensure(Object.values(gcdDegrees).every(d => d === 0), "Degenerate data");
  // Ordinary least squares in the affine chart. Testing the c-direction adds X^2
  // after the constant and X tangent directions have been eliminated.
  const sx = sum(x), sy = sum(y), variance = count * dot(x, x) - sx * sx;
  const slopeNumerator = count * dot(x, y) - sx * sy;
  const interceptNumerator = sy * variance - slopeNumerator * sx;
  const residualNumerator = x.map((v, i) =>
    count * slopeNumerator * v + interceptNumerator - count * variance * y[i]);
  const curvature = dot(residualNumerator, x.map(v => v * v));
  ensure(slopeNumerator !== 0n && curvature !== 0n, "Affine-chart test");
  return { x: x.map(Number), y: y.map(Number), criticalDegree: critical.length - 1,
    primitiveCriticalPolynomial: critical.map(String), gcdDegrees,
    affineSlopeNumerator: String(slopeNumerator), affineCurvatureNumerator: String(curvature) };
}

function run() {
  const primeCircles = Array.from({ length: 15 }, (_, i) => primeCircle(i + 2));
  const coefficients = [3, 4].map(coefficientCheck);
  ensure(coefficients[0].positive === 88 && coefficients[1].positive === 2921, "Polynomial support");
  const minima = [[2, 6], [3, 36], [4, 240]].map(([n, bound]) => squareMinima(n, bound));
  const series = seriesCoefficients(64);
  const mobius = [];
  for (let n = 4; n <= 10; n++) {
    const x = Array.from({ length: n }, (_, i) => BigInt(i * i + 2 * i));
    const y = Array.from({ length: n }, (_, i) => BigInt((7 * i * i + 3 * i + 5) % 17 + i % 3));
    mobius.push(mobiusCase(x, y));
  }
  return { primeCircles, coefficients, minima, series, mobius };
}

console.log(JSON.stringify(run(), null, 2));
