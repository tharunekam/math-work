// Independently check the finite windows and joint costs using outward rounding.
const common = [3, 5, 7, 13, 127, 211, 421];
const extras = [
  [3301, 8191, 16381, 26407],
  [3391, 6781, 13567, 53887],
  [3391, 8191, 13567, 16381],
  [3391, 8191, 13567, 27127],
];
const exponentLimit = 262144;
const grid = 1n << 144n;
const scale = 1000000000000n;

function fraction(numerator, denominator = 1n) {
  let a = BigInt(numerator);
  let b = BigInt(denominator);
  while (b !== 0n) [a, b] = [b, a % b];
  return { n: BigInt(numerator) / a, d: BigInt(denominator) / a };
}

function times(x, y) {
  return fraction(x.n * y.n, x.d * y.d);
}

function inverse(x) {
  return fraction(x.d, x.n);
}

function componentCount(primes) {
  const left = new Set(primes);
  let count = 0;
  for (const seed of primes) {
    if (!left.delete(seed)) continue;
    let touchesFive = false;
    const stack = [seed];
    while (stack.length) {
      const p = stack.pop();
      if (p === 5) touchesFive = true;
      for (const q of left) {
        if ((p + 1) % q === 0 || (q + 1) % p === 0) {
          left.delete(q);
          stack.push(q);
        }
      }
    }
    if (!touchesFive) count++;
  }
  return count;
}

function makeCase(extra) {
  const core = [...common, ...extra];
  const room = core.reduce((v, p) => times(v, fraction(p, p + 1)), fraction(2));
  const tail = fraction(3932160, 3932159);
  const centers = [fraction(5, 4), fraction(4, 5), fraction(16, 13), fraction(13, 16)];
  const windows = centers.map(center => {
    const shift = center.n < center.d ? fraction(2) : fraction(1);
    const normalized = times(center, shift);
    const maxRatio = times(normalized, tail);
    return { left: times(normalized, inverse(tail)), right: times(maxRatio, room), maxRatio };
  });
  windows.push({ left: fraction(1), right: times(tail, room), maxRatio: tail });
  return {
    windows,
    exceptions: componentCount(core),
    excessCapacity: Number((room.n - room.d) * scale / room.d),
    minima: Array(5).fill(Infinity),
    witnesses: Array(5).fill(null),
    first: Array(5).fill(null),
  };
}

function ceiling(n, d) {
  return (n + d - 1n) / d;
}

const cases = extras.map(makeCase);
let low = grid;
let high = grid;
for (let t = 0; t <= exponentLimit; t++) {
  for (const row of cases) {
    for (let j = 0; j < row.windows.length; j++) {
      if (j === 4 && t === 0) continue;
      const { left, right, maxRatio } = row.windows[j];
      if (high * left.d < grid * left.n || low * right.d > grid * right.n) continue;
      if (low * left.d < grid * left.n || high * right.d > grid * right.n) {
        throw Error("Boundary unresolved at exponent " + t);
      }
      const denominator = grid * maxRatio.n;
      const lowExcess = low * maxRatio.d - denominator;
      const highExcess = high * maxRatio.d - denominator;
      const lowerGap = lowExcess > 0n ? scale * lowExcess / denominator : 0n;
      const upperGap = highExcess > 0n ? scale * highExcess / denominator : 0n;
      if (lowerGap !== upperGap) throw Error("Cost unresolved at exponent " + t);
      if (row.first[j] === null) row.first[j] = t;
      const score = (j === 4 ? 400 : 64) * t + Number(lowerGap);
      if (score < row.minima[j]) {
        row.minima[j] = score;
        row.witnesses[j] = t;
      }
    }
  }
  low *= 53n;
  high *= 53n;
  if (low < 64n * grid && high >= 64n * grid) throw Error("Ambiguous normalization");
  const divisor = low >= 64n * grid ? 64n : 32n;
  low /= divisor;
  high = ceiling(high, divisor);
}

const results = cases.map(row => {
  const lower = [[7, 8, 0, 0], [3, 4, 4, 4]].map(counts => {
    const scores = counts.flatMap((n, j) => Array(n).fill(row.minima[j])).sort((a, b) => a - b);
    const required = scores.slice(0, scores.length - row.exceptions).reduce((a, b) => a + b);
    if (required <= 64 * exponentLimit + row.excessCapacity) throw Error("Four-prime contradiction failed");
    return Math.floor((required - row.excessCapacity) / 64);
  });
  const evenUpper = row.exceptions + Math.floor((400 * exponentLimit + row.excessCapacity) / row.minima[4]);
  if (evenUpper > 9) throw Error("Nonsquarefree-divisor count failed");
  return {
    exceptions: row.exceptions,
    minimum_scores: row.minima,
    minimizing_exponents: row.witnesses,
    excess_capacity: row.excessCapacity,
    implied_lower_floor: lower,
    even_nonsquarefree_upper: evenUpper,
  };
});
console.log(JSON.stringify(results, null, 2));
