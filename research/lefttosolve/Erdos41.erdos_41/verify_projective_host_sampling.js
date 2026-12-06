"use strict";

// Exact checks for ProjectiveChartHostSampling.md and its maximality gadget.
// Run with node verify_projective_host_sampling.js.
function insist(condition, detail) {
  if (!condition) throw new Error(detail);
}

function digits(x, q, h) {
  const d = [];
  for (let i = 0; i < h; ++i) {
    d.push(x % q);
    x = Math.floor(x / q);
  }
  return d;
}

function index(d, q) {
  let x = 0;
  for (let i = d.length - 1; i >= 0; --i) x = x * q + d[i];
  return x;
}

function unique(row, h) {
  const seen = new Set();
  let collisions = 0;
  function visit(left, start, sum) {
    if (left === 0) {
      if (seen.has(sum)) ++collisions;
      seen.add(sum);
      return;
    }
    for (let i = start; i < row.length; ++i)
      visit(left - 1, i, sum + row[i]);
  }
  visit(h, 0, 0);
  return collisions === 0;
}

const report = {fields: 0, affineSamples: 0, firstMomentChecks: 0,
                secondMomentChecks: 0, permanentObstructions: 0};
for (const [q, h] of [[2, 3], [2, 5], [3, 2], [3, 3], [3, 4], [5, 2], [5, 3], [7, 2]]) {
  const Q = q ** h;
  const vectors = Array.from({length: Q}, (_, x) => digits(x, q, h));
  const masks = Array.from({length: Q}, (_, x) => [
    x === 0, x !== 0, x % 3 === 2, x % 11 < 3, x < Math.sqrt(Q),
    (x * x + x + 1) % 7 < 4, x > Q / 3 && x % 5 !== 1, true, false
  ]);
  const filters = masks[0].length;
  const sizes = Array(filters).fill(0);
  for (const mask of masks)
    mask.forEach((inside, i) => { if (inside) ++sizes[i]; });
  const first = Array(filters).fill(0), second = Array(filters).fill(0);
  for (let v = 0; v < Q; ++v) {
    for (let u = 1; u < Q; ++u) {
      const counts = Array(filters).fill(0);
      for (let a = 0; a < q; ++a) {
        const coords = vectors[v].map((x, i) => (x + a * vectors[u][i]) % q);
        masks[index(coords, q)].forEach((inside, i) => { if (inside) ++counts[i]; });
      }
      counts.forEach((n, i) => { first[i] += n; second[i] += n * (n - 1); });
      ++report.affineSamples;
    }
  }
  sizes.forEach((size, i) => {
    insist(first[i] === q * size * (Q - 1), "one-point sum");
    insist(second[i] === q * (q - 1) * size * (size - 1), "ordered two-point sum");
    ++report.firstMomentChecks;
    ++report.secondMomentChecks;
  });
  ++report.fields;
}
for (let h = 2; h <= 8; ++h) {
  const old = [1, 2, h + 2];
  for (let k = 1; k <= 6; ++k) {
    const y = (h + 2) * (h + 1) + k;
    insist(unique(old.concat(y), h), "bad admissible target");
    let d = h * (y + Math.max(...old) + 1) + 1;
    const inHost = x => !Number.isInteger(Math.sqrt(x));
    while (!inHost(y + d) || !inHost(y + 2 * d)) ++d;
    const blocked = old.concat(y + d, y + 2 * d);
    insist(unique(blocked, h), "gadget admitted collision");
    insist(!unique(blocked.concat(y), h), "failed to rule out target");
    ++report.permanentObstructions;
  }
}
console.log(JSON.stringify(report));
