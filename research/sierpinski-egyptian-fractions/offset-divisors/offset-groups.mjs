export function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}

export function divisors(n) {
  const values = [];
  for (let k = 1; k * k <= n; ++k) {
    if (n % k !== 0) continue;
    values.push(k);
    if (k * k !== n) values.push(n / k);
  }
  return values.sort((a, b) => a - b);
}

function inverse(a, m) {
  let [u, v, s, t] = [a, m, 1, 0];
  while (v !== 0) {
    const quotient = Math.floor(u / v);
    [u, v, s, t] = [v, u % v, t, s - quotient * t];
  }
  if (u !== 1) throw Error("A scale divisor is not a unit");
  return (s % m + m) % m;
}

export function classify(m, report) {
  const B = (m + 1) / 5;
  const scaleDivisors = divisors(B);
  const targets = new Uint8Array(m);
  const visited = new Uint8Array(m);

  for (const a of scaleDivisors) {
    for (const b of scaleDivisors) targets[(m - b * inverse(a, m) % m) % m] = 1;
  }

  let units = 0, direct = 0, growth = 0, subgroups = 0, largestFailure = 0;
  const failuresByOrder = {};

  for (let residue = 1; residue < m; ++residue) {
    if (gcd(residue, m) !== 1) continue;
    ++units;
    direct += targets[residue];
    if (visited[residue]) continue;

    const powers = [1];
    for (let x = residue; x !== 1; x = x * residue % m) powers.push(x);
    const order = powers.length;
    const reachesTarget = powers.some(x => targets[x] === 1);
    ++subgroups;
    if (!reachesTarget) {
      largestFailure = Math.max(largestFailure, order);
      failuresByOrder[order] = (failuresByOrder[order] || 0) + 1;
    }

    for (let e = 0; e < order; ++e) {
      if (gcd(e, order) !== 1) continue;
      const generator = powers[e];
      if (visited[generator]) throw Error("A generator belongs to two cyclic subgroups");
      visited[generator] = 1;
      if (reachesTarget) ++growth;
      if (report) report(generator, reachesTarget);
    }
  }
  if (visited.reduce((a, b) => a + b, 0) !== units) throw Error("Missing unit");
  return {
    m, B, linear_coefficient: 278460 / (m + 1), scale_divisors: scaleDivisors,
    units, direct, growth, cyclic_subgroups: subgroups, largest_ineligible_order: largestFailure,
    ineligible_subgroups_by_order: failuresByOrder,
    max_growing_factors_in_failure: Math.floor(m / 2) - scaleDivisors.length,
  };
}

function dimension(rows, key) {
  let numerator = 0n, denominator = 1n;
  for (const row of rows) {
    const n = BigInt(row[key]), d = BigInt(row.units);
    numerator = numerator * d + denominator * n;
    denominator *= d;
    let a = numerator, b = denominator;
    while (b !== 0n) [a, b] = [b, a % b];
    numerator /= a;
    denominator /= a;
  }
  return { numerator: String(numerator), denominator: String(denominator),
    decimal: Number(numerator) / Number(denominator) };
}

export function analyze() {
  const offsets = divisors(278460).filter(d => d % 5 === 0).map(d => classify(d - 1));
  const sum = key => offsets.reduce((total, row) => total + row[key], 0);
  return {
    progression: 278460, offsets,
    dimensions: { direct: dimension(offsets, "direct"), growth: dimension(offsets, "growth") },
    total_max_growing_factors_in_failure: sum("max_growing_factors_in_failure"),
    total_cyclic_subgroups: sum("cyclic_subgroups"), total_unit_classes: sum("units"),
    total_direct: sum("direct"), total_growth: sum("growth"),
  };
}
