import { analyze, classify, divisors, gcd } from "./offset-groups.mjs";

function primeFactors(n) {
  const primes = [];
  for (let p = 2; p * p <= n; ++p) {
    if (n % p !== 0) continue;
    primes.push(p);
    while (n % p === 0) n /= p;
  }
  if (n > 1) primes.push(n);
  return primes;
}

function powMod(base, exponent, modulus) {
  let value = 1;
  while (exponent > 0) {
    if (exponent % 2) value = value * base % modulus;
    base = base * base % modulus;
    exponent = Math.floor(exponent / 2);
  }
  return value;
}

function exponentGenerators(phi) {
  const exponents = primeFactors(phi);
  const marked = new Uint8Array(phi);
  const units = [1];
  marked[1] = 1;
  for (let u = 2; u < phi; ++u) {
    if (marked[u] || gcd(u, phi) !== 1) continue;
    exponents.push(u);
    const previousGroup = units.slice();
    for (let power = u; !marked[power]; power = power * u % phi) {
      for (const a of previousGroup) {
        const v = a * power % phi;
        units.push(v);
        marked[v] = 1;
      }
    }
  }
  return exponents;
}

function verifyOffset(m) {
  const B = (m + 1) / 5;
  const units = [];
  for (let r = 1; r < m; ++r) if (gcd(r, m) === 1) units.push(r);
  const exponents = exponentGenerators(units.length);

  // Indexed reverse edges make reachability independent of cyclic subgroup enumeration.
  const starts = new Uint32Array(m + 1);
  for (const u of units) {
    for (const e of exponents) ++starts[powMod(u, e, m) + 1];
  }
  for (let v = 1; v <= m; ++v) starts[v] += starts[v - 1];
  const cursor = starts.slice();
  const edges = new Uint32Array(starts[m]);
  for (const u of units) {
    for (const e of exponents) edges[cursor[powMod(u, e, m)]++] = u;
  }

  const reached = new Uint8Array(m);
  const queue = [];
  for (let a = 1; a <= B; ++a) {
    if (B % a !== 0) continue;
    for (let b = 1; b <= B; ++b) {
      if (B % b !== 0) continue;
      const root = (m - 5 * b * (B / a) % m) % m;
      if (!reached[root]) { reached[root] = 1; queue.push(root); }
    }
  }

  const immediate = queue.length;
  for (let i = 0; i < queue.length; ++i) {
    const v = queue[i];
    for (let j = starts[v]; j < starts[v + 1]; ++j) {
      const u = edges[j];
      if (!reached[u]) { reached[u] = 1; queue.push(u); }
    }
  }
  let checked = 0;
  const row = classify(m, (r, positive) => {
    if (Boolean(reached[r]) !== positive) throw Error("Class mismatch: modulus " + m + ", residue " + r);
    ++checked;
  });
  if (checked !== units.length || row.direct !== immediate || row.growth !== queue.length) {
    throw Error("Aggregate discrepancy at modulus " + m);
  }
  return {
    offset: m, classes_verified: checked, power_graph_edges: edges.length,
    direct_targets: immediate, growing_classes: queue.length, exponent_generators: exponents,
  };
}

function crossCheck() {
  const rows = divisors(278460).filter(t => t % 5 === 0).map(t => verifyOffset(t - 1));
  const sum = key => rows.reduce((total, row) => total + row[key], 0);
  return { checked_offsets: rows.length, checked_unit_classes: sum("classes_verified"),
    checked_edges: sum("power_graph_edges"), rows };
}

console.log(JSON.stringify({ arithmetic: analyze(), verification: crossCheck() }, null, 2));
