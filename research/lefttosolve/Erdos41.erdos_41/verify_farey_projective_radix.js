"use strict";

// Integer tag scans and exact rational comparisons for FareyProjectiveRadix.md.
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}
function insist(condition, message) {
  if (!condition) throw new Error(message);
}
function better(a, b) { return a.num * b.den < b.num * a.den; }
function coeff(h) {
  if (h === 2) return {num: 3, den: 1};
  if (h % 2) return {num: (3 * h * h + 1) / 4, den: 1};
  if (h % 4 === 0) return {num: 3 * h * h / 4 + 1, den: 1};
  if (h <= 14) return {num: 4 * (h - 1) * h * h - h * (h - 1) ** 2 + h,
                       den: 4 * (h - 1)};
  return {num: 3 * h * h / 4 + 4, den: 1};
}
function blockSize(h, K) {
  let best = null;
  for (let i = 1; i <= K; ++i) for (let j = K + 1 - i; j <= K; ++j) {
    if (gcd(i, j) !== 1) continue;
    const beta = h * (i + j) - i * j;
    if (best && beta >= best.beta) continue;
    let a = 0;
    while ((a * j + 1) % i !== 0) ++a;
    const b = (a * j + 1) / i, tag = a * (h - j) + b * h - 1;
    best = {i, j, a, b, beta, tag};
  }
  return best;
}
const report = {orders: 0, overlapRanges: 0, tagInequalities: 0,
                directScans: 0, agreement: []};
for (let h = 2; h <= 100; ++h) {
  let optimum = {num: Infinity, den: 1};
  const direct = Array(h).fill(Infinity);
  if (h <= 24) {
    for (let beta = 2 * h - 1; beta <= h * h; ++beta) {
      for (let tag = h - 1; tag <= beta - h; ++tag) {
        for (let k = 1; k < h; ++k) {
          const v = (tag * k) % beta;
          if (v < h - k || v > beta - h) break;
          direct[k] = Math.min(direct[k], beta);
        }
      }
    }
  }
  for (let K = 1; K < h; ++K) {
    const d = blockSize(h, K);
    for (let k = 1; k <= K; ++k) {
      const x = (k * d.tag) % d.beta;
      insist(x >= h - k && x <= d.beta - h, "infeasible Farey tag");
      ++report.tagInequalities;
    }
    if (h <= 24) {
      insist(direct[K] === d.beta, "direct integer scan gives different optimum");
      ++report.directScans;
    }
    const f = {num: h * d.beta, den: K + 1};
    if (better(f, optimum)) optimum = f;
    ++report.overlapRanges;
  }
  const closed = coeff(h);
  insist(optimum.num * closed.den === optimum.den * closed.num, "closed form disagrees");
  if (h <= 14) {
    const g = gcd(optimum.num, optimum.den);
    report.agreement.push([h, optimum.num / g, optimum.den / g]);
  }
  ++report.orders;
}
console.log(JSON.stringify(report));
