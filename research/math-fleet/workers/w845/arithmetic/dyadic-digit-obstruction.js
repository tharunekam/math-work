"use strict";

// node dyadic-digit-obstruction.js
// Enumerate every truncation of F_k = product_j (1+s[k,j] X^(k*2^j))
// relevant through degree 22. All coefficient arithmetic uses BigInt.
const HORIZON = 22;

function places(degree) {
  const pairs = [];
  for (let k = 1; k <= 9; k++) {
    for (let bit = 1, j = 0; k * bit <= degree; bit *= 2, j++) {
      if (k * bit === degree) pairs.push([k, j]);
    }
  }
  return pairs;
}

// Binomials with equal exponent commute, so only their negative count
// matters. The substitution X -> -X lets us fix s[1,0]=+1.
function grouped() {
  const initial = Array(HORIZON + 1).fill(0n);
  initial[0] = 1n;
  let live = [{poly: initial, negative: []}];
  const ledger = [];
  let last = [];
  for (let d = 1; d <= HORIZON; d++) {
    const multiplicity = places(d).length;
    const next = [];
    if (d === HORIZON) last = live.map(h => ({
      negative_counts_at_nonempty_degrees: h.negative,
      degree_22_coefficient: String(h.poly[d])
    }));
    for (const history of live) {
      for (let neg = 0; neg <= multiplicity; neg++) {
        if (d === 1 && neg !== 0) continue;
        const atDegree = history.poly[d] + BigInt(multiplicity - 2 * neg);
        if (atDegree < -1n || 1n < atDegree) continue;
        const poly = history.poly.slice();
        for (let factor = 0; factor < multiplicity; factor++) {
          const sign = factor < neg ? -1n : 1n;
          for (let n = HORIZON; n >= d; n--) poly[n] += sign * poly[n - d];
        }
        if (poly[d] !== atDegree) throw Error("group coefficient mismatch");
        const negative = multiplicity ? [...history.negative, [d, multiplicity, neg]] : history.negative;
        next.push({poly, negative});
      }
    }
    live = next;
    ledger.push({degree: d, multiplicity, surviving_signatures: live.length});
  }
  return {ledger, final_degree_21_signatures: last};
}

// Independent replay. No grouping, sign normalization, or binomial polynomial
// multiplication. Every digit sign is labelled by its original row and bit
// position. Construct row entries from the binary expansion, then convolve the
// nine signed partition rows directly in their original weight order.
function rowSign(multiplicity, digits) {
  let m = multiplicity;
  let sign = 1n;
  for (let j = 0; m !== 0; j++, m = Math.floor(m / 2)) {
    if (m % 2 === 1) {
      if (digits[j] !== 1 && digits[j] !== -1) throw Error("missing digit");
      sign *= BigInt(digits[j]);
    }
  }
  return sign;
}

function directCoefficient(digits, degree) {
  let p = Array(degree + 1).fill(0n);
  p[0] = 1n;
  for (let k = 1; k <= 9; k++) {
    const q = Array(degree + 1).fill(0n);
    for (let j = 0; k * j <= degree; j++) {
      const sign = rowSign(j, digits[k - 1]);
      for (let n = k * j; n <= degree; n++) q[n] += sign * p[n - k * j];
    }
    p = q;
  }
  return p[degree];
}

function ungrouped() {
  let live = [Array.from({length: 9}, () => [])];
  const ledger = [];
  const lastCoefficients = {};
  for (let degree = 1; degree <= HORIZON; degree++) {
    const digits = places(degree);
    const next = [];
    for (const previous of live) {
      for (let mask = 0; mask < 2 ** digits.length; mask++) {
        const assignment = previous.map(row => row.slice());
        digits.forEach(([k,j], i) => { assignment[k - 1][j] = (mask >> i) & 1 ? -1 : 1; });
        const c = directCoefficient(assignment, degree);
        if (degree === HORIZON) lastCoefficients[String(c)] = (lastCoefficients[String(c)] || 0) + 1;
        if (-1n <= c && c <= 1n) next.push(assignment);
      }
    }
    live = next;
    ledger.push({degree, surviving_labelled_assignments: live.length});
  }
  return {ledger, degree_22_coefficients_from_all_degree_21_assignments: lastCoefficients};
}

function certificate() {
  const byCount = grouped();
  const byDigits = ungrouped();
  if (byCount.ledger[20].surviving_signatures !== 1 || byCount.ledger[21].surviving_signatures !== 0
      || byCount.final_degree_21_signatures[0].degree_22_coefficient !== "2"
      || JSON.stringify(byDigits.degree_22_coefficients_from_all_degree_21_assignments) !== '{"2":48}'
      || byDigits.ledger[21].surviving_labelled_assignments !== 0) throw Error("unexpected frontier");
  return {horizon: HORIZON, grouped: byCount, ungrouped: byDigits};
}

module.exports = {certificate};
if (require.main === module) process.stdout.write(JSON.stringify(certificate(), null, 2) + "\n");
