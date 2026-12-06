'use strict';

const scale = 1n << 256n;
function ceilQuotient(a, b) {
  return (a + b - 1n) / b;
}

// Enclose the correction factor for a support of n elements with minimum M.
// The upper bound uses the first six elementary symmetric functions of the
// maximal reciprocal sequence 1/M, 1/(2M), ... and a geometric tail.
function independentLeading(maximum) {
  const factorial = [1n];
  for (let i = 1; i <= maximum + 2; ++i) {
    factorial.push(factorial[i - 1] * BigInt(i));
  }

  const bounds = new Map();
  function enclosure(d, n, minimum) {
    const key = [d, n, minimum].join(',');
    if (bounds.has(key)) return bounds.get(key);
    const m = BigInt(minimum);
    const lower = scale + scale / (m * BigInt(d + n - 1));
    let term = scale;
    let upper = scale;
    for (let k = 1; k <= Math.min(n, 6); ++k) {
      const power = 1n << BigInt(n - k);
      const den = m * BigInt(d + n - k) * ((1n << BigInt(k)) - 1n) * power;
      term = ceilQuotient(term * (2n * power - 1n), den);
      upper += term;
    }
    if (n > 6) upper += ceilQuotient(term, m - 1n);
    const interval = [lower, upper];
    bounds.set(key, interval);
    return interval;
  }

  const cases = [];
  let eligible = 0;
  for (let s = 3; s <= maximum; s += 2) {
    if (s % 3 === 1) continue;
    for (let t = 3; t <= maximum; t += 2) {
      if (s === t + 2) continue;
      ++eligible;
      const ordinary = factorial[s];
      const exceptional = factorial[t + 2] / 2n;
      const center = exceptional.toString(2).length - ordinary.toString(2).length;
      for (let difference = center - 3; difference <= center + 3; ++difference) {
        const left = ordinary << BigInt(Math.max(difference, 0));
        const right = exceptional << BigInt(Math.max(-difference, 0));
        const gap = left > right ? left - right : right - left;
        if (!gap) throw Error('Equal dyadic leading coefficients');
        const larger = left > right ? left : right;
        for (let minimum = 2; BigInt(minimum) * gap < larger; minimum *= 2) {
          if (!Number.isSafeInteger(minimum)) throw Error('Unsafe minimum');
          const [ll, lu] = enclosure(1, s, minimum);
          const [rl, ru] = enclosure(3, t, minimum);
          if (left * ll <= right * ru && right * rl <= left * lu) {
            cases.push([s, t, minimum, difference]);
          }
        }
      }
    }
  }
  return {eligible, cases};
}

module.exports = {independentLeading};
