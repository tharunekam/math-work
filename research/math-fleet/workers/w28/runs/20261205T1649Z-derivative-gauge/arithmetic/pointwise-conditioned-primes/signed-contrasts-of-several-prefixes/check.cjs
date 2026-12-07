'use strict';

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function determinant(matrix) {
  if (matrix.length === 0) return 1;
  return matrix[0].reduce((sum, value, column) => {
    const minor = matrix.slice(1).map(row => row.filter((_, i) => i !== column));
    return sum + (-1) ** column * value * determinant(minor);
  }, 0);
}

function audit(k) {
  const primes = [2n, 3n, 5n, 7n];
  const masks = Array.from({length: 2 ** primes.length}, (_, bitmask) => {
    let n = 1n, phi = 1n, ordinaryWeight = 1n;
    for (let i = 0; i < primes.length; i++) {
      if (bitmask >> i & 1) {
        n *= primes[i];
        phi *= primes[i] - 1n;
      } else {
        ordinaryWeight *= primes[i] - 1n;
      }
    }
    return {bitmask, n, phi, ordinaryWeight};
  });
  const quotientTotals = new Map();
  const codes = new Map();
  const ground = primes.reduce((a, p) => a * p, 1n);
  const tuples = masks.length ** k;
  for (let ordinal = 0; ordinal < tuples; ordinal++) {
    let rest = ordinal;
    const tuple = Array.from({length: k}, () => {
      const value = masks[rest % masks.length];
      rest = Math.floor(rest / masks.length);
      return value;
    });
    const ref = tuple[k - 1];
    const quotient = tuple.slice(0, -1).map(item => {
      const num = item.phi * ref.n, den = item.n * ref.phi, divisor = gcd(num, den);
      return String(num / divisor) + '/' + String(den / divisor);
    }).join(',');
    let contrastCode = 0, theory = 1n;
    for (let i = 0; i < primes.length; i++) {
      const pattern = tuple.reduce((bits, m, r) => bits + ((m.bitmask >> i & 1) << r), 0);
      const constant = pattern === 0 || pattern === 2 ** k - 1;
      contrastCode = contrastCode * (2 ** k - 1) + (constant ? 0 : pattern);
      const w = tuple.reduce((count, m) => count + (m.bitmask >> i & 1), 0);
      const base = primes[i] - 1n;
      theory *= constant ? base ** BigInt(k) + 1n : base ** BigInt(k - w);
    }
    const previous = codes.get(quotient);
    if (previous && (previous.contrastCode !== contrastCode || previous.theory !== theory)) {
      throw Error('arithmetic contrast failed to recover its nonconstant patterns');
    }
    codes.set(quotient, {contrastCode, theory});
    const common = tuple.reduce((d, m) => gcd(d, m.n), tuple[0].n);
    const sharedPhi = masks.find(m => m.n === common).phi;
    const actual = tuple.reduce((a, m) => a * m.ordinaryWeight, 1n);
    const allZeroConstantWeight = primes.reduce((a, prime, i) => {
      const w = tuple.reduce((n, m) => n + (m.bitmask >> i & 1), 0);
      return a * (prime - 1n) ** BigInt(w === k ? k : k - w);
    }, 1n);
    if (actual * sharedPhi ** BigInt(k) !== allZeroConstantWeight) throw Error('common-mask odds');
    quotientTotals.set(quotient, (quotientTotals.get(quotient) || 0n) + actual);
  }
  let total = 0n;
  for (const [q, count] of quotientTotals) {
    if (count !== codes.get(q).theory) throw Error('quotient marginal');
    total += count;
  }
  if (total !== ground ** BigInt(k) || codes.size !== (2 ** k - 1) ** primes.length) {
    throw Error('joint census');
  }
  const columns = Array.from({length: 2 ** k - 2}, (_, j) => {
    const v = j + 1, last = v >> (k - 1) & 1;
    return Array.from({length: k - 1}, (_, i) => (v >> i & 1) - last);
  });
  let bases = 0, maxAbsDet = 0;
  function extend(rows, start) {
    if (rows.length === k - 1) {
      const absDet = Math.abs(determinant(rows));
      if (absDet > 0) {
        bases++;
        maxAbsDet = Math.max(maxAbsDet, absDet);
      }
      return;
    }
    for (let i = start; i < columns.length; i++) extend([...rows, columns[i]], i + 1);
  }
  extend([], 0);
  return {copies: k, orderedTuples: tuples, distinctRationalContrasts: codes.size,
          totalPriorNumerator: String(total), independentFullRankPatternSets: bases, maxAbsDet};
}

const receipts = [2, 3, 4].map(audit);
if (receipts[2].maxAbsDet !== 2) throw Error('the four-copy sample must include non-unimodular pivots');
console.log(JSON.stringify(receipts, null, 2));
