'use strict';

// Exact conditional expectations for a sum of squared checkpoint deviations.
// Site masks and all statistical arithmetic use arbitrary-precision integers.

function invariant(ok, message) {
  if (!ok) throw new Error(message);
}

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}

function reduced(n, d) {
  const g = gcd(n, d);
  return { n: n / g, d: d / g };
}

function size(mask) {
  let count = 0;
  while (mask !== 0n) {
    mask &= mask - 1n;
    count++;
  }
  return count;
}

function bit(i) { return 1n << BigInt(i); }
function prefix(n) { return bit(n) - 1n; }

function edgeMask(edge, n) {
  invariant(edge.length >= 2 && edge.length <= 6, 'Expected edge size 2 through 6');
  let mask = 0n;
  for (const site of edge) {
    invariant(Number.isSafeInteger(site) && site >= 0 && site < n, 'Unknown site');
    invariant((mask & bit(site)) === 0n, 'Duplicate site');
    mask |= bit(site);
  }
  return mask;
}

function add(poly, mask, coefficient) {
  const next = (poly.get(mask) || 0n) + coefficient;
  if (next === 0n) poly.delete(mask);
  else poly.set(mask, next);
}

function makeGroup(indicators, threshold, lower, a, q) {
  const width = indicators.reduce((m, mask) => Math.max(m, size(mask)), 0);
  const scale = q ** BigInt(width);
  let numerator = 0n;
  for (const mask of indicators) {
    const s = BigInt(size(mask));
    numerator += a ** s * q ** (BigInt(width) - s);
  }
  const mean = reduced(numerator, scale);
  const gap = lower ? mean.n - threshold * mean.d : threshold * mean.d - mean.n;
  invariant(gap > 0n, 'Failure threshold must be strictly beyond the expected value');
  return { indicators, mean, gap };
}

function buildPolynomial(groups) {
  let denominator = 1n;
  for (const { gap } of groups) {
    const square = gap * gap;
    denominator = denominator / gcd(denominator, square) * square;
  }
  const coeffs = new Map();
  for (const { indicators, mean, gap } of groups) {
    const scale = denominator / (gap * gap);
    const { n, d } = mean;
    add(coeffs, 0n, scale * n * n);
    for (let i = 0; i < indicators.length; i++) {
      add(coeffs, indicators[i], scale * (d * d - 2n * n * d));
      for (let j = 0; j < i; j++) {
        add(coeffs, indicators[i] | indicators[j], scale * 2n * d * d);
      }
    }
  }
  return { coeffs, denominator };
}

function conditionalSelection(instance) {
  const n = instance.n;
  invariant(Number.isSafeInteger(n) && n > 0, 'Positive finite site count required');
  const a = BigInt(instance.numerator), q = BigInt(instance.denominator);
  invariant(0n < a && a < q, 'Sampling probability must lie strictly between 0 and 1');
  const edges = instance.edges.map(e => edgeMask(e, n));
  invariant(new Set(edges).size === edges.length, 'List each support once');

  const groups = [];
  for (const check of instance.checkpoints) {
    const end = check.end, limit = check.degreeLimit;
    invariant(Number.isSafeInteger(end) && end >= 1 && end <= n, 'Invalid checkpoint');
    invariant(Number.isSafeInteger(limit) && limit >= 1, 'Invalid degree limit');
    invariant(Number.isSafeInteger(check.minSelected) && check.minSelected >= 0 && check.minSelected <= end, 'Invalid selection quota');
    invariant(Number.isSafeInteger(check.maxTriggered) && check.maxTriggered >= 0, 'Invalid activation quota');
    const vertices = Array.from({ length: end }, (_, i) => bit(i));
    const inPrefix = edges.filter(e => (e & ~prefix(end)) === 0n);
    let high = 0n;
    for (const v of vertices) {
      const degree = inPrefix.reduce((sum, e) => sum + Number((e & v) !== 0n), 0);
      if (degree > limit) high |= v;
    }
    const projections = inPrefix.map(e => e & ~high).filter(e => size(e) >= 2);
    const exceptions = inPrefix.length - projections.length;
    groups.push(makeGroup(vertices, BigInt(check.minSelected - 1), true, a, q));
    groups.push(makeGroup(projections, BigInt(check.maxTriggered) + 1n - BigInt(exceptions), false, a, q));
  }

  const { coeffs, denominator } = buildPolynomial(groups);
  const maxWidth = [...coeffs.keys()].reduce((m, mask) => Math.max(m, size(mask)), 0);
  const factors = Array.from({ length: maxWidth + 1 }, (_, k) =>
    a ** BigInt(k) * q ** BigInt(maxWidth-k));
  const normalized = denominator * q ** BigInt(maxWidth);

  function score(accepted, rejected) {
    const fixed = accepted | rejected;
    let sum = 0n;
    for (const [mask, coefficient] of coeffs) {
      if ((mask & rejected) === 0n) sum += coefficient * factors[size(mask & ~fixed)];
    }
    return sum;
  }

  let accepted = 0n, rejected = 0n;
  const initial = score(accepted, rejected);
  let current = initial;
  for (let i = 0; i < n; i++) {
    const v = bit(i);
    const yes = score(accepted | v, rejected), no = score(accepted, rejected | v);
    invariant(q * current === a * yes + (q-a) * no, 'Conditional expectation identity');
    if (yes <= no) { accepted |= v; current = yes; }
    else { rejected |= v; current = no; }
  }
  invariant(0n <= current && current <= initial, 'Nonincreasing alteration score');

  let deleted = 0n;
  for (const e of edges) {
    if ((e & accepted) === e) deleted |= bit(e.toString(2).length - 1);
  }
  const kept = accepted & ~deleted;
  invariant(edges.every(e => (e & kept) !== e), 'Independent output');
  const bounds = instance.checkpoints.map(c => {
    const inside = prefix(c.end);
    const active = edges.filter(e => (e & (accepted & inside)) === e).length;
    const selected = size(accepted & inside), retained = size(kept & inside);
    const met = selected >= c.minSelected && active <= c.maxTriggered;
    invariant(retained >= selected - active, 'Prefix deletion accounting');
    invariant(current >= normalized || met, 'A failed event must have score at least one');
    return { end: c.end, selected, active, retained, guaranteedQuota: c.minSelected-c.maxTriggered, met };
  });
  function fraction(x) {
    const f = reduced(x, normalized);
    return f.n.toString() + '/' + f.d.toString();
  }
  return { initialScore: fraction(initial), finalScore: fraction(current),
    initialCertificate: initial < normalized, finalCertificate: current < normalized,
    keptSites: Array.from({ length: n }, (_, i) => i).filter(i => (kept & bit(i)) !== 0n), bounds };
}

module.exports = { conditionalSelection };

if (require.main === module) {
  const fs = require('node:fs');
  const instance = JSON.parse(fs.readFileSync(0, 'utf8'));
  console.log(JSON.stringify(conditionalSelection(instance), null, 2));
}
