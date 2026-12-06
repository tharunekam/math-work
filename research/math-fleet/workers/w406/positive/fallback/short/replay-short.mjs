import fs from "node:fs";
import { pathToFileURL } from "node:url";

function key(state) {
  return [state.level, state.b, state.c, state.D, state.X.join(",")].join("|");
}

function requireTest(ok, description) {
  if (!ok) throw new Error(description);
}

function isPrime(n) {
  if (n < 2n) return false;
  if (n % 2n === 0n) return n === 2n;
  for (let d = 3n; d * d <= n; d += 2n) {
    if (n % d === 0n) return false;
  }
  return true;
}

function excluded(q) {
  return q === 23n || q === 137n || q === 547n;
}

function strictUnitSum(terms) {
  const denominator = terms.reduce((product, [, d]) => product * d, 1n);
  const numerator = terms.reduce((sum, [n, d]) => sum + n * (denominator / d), 0n);
  return numerator < denominator;
}

function checkRow(state, row, stats) {
  const z = BigInt(row.z);
  const H = BigInt(row.H);
  const e = BigInt(row.e);
  const scale = BigInt(row.scale);
  const rate = BigInt(row.rate);
  const costs = row.costs.map(BigInt);
  const { level, b, c, X } = state;
  const D = BigInt(state.D);
  const K = X.reduce((product, f) => product * BigInt(f), 3n ** BigInt(c + 1));
  const where = key(state);

  requireTest(e >= 2n && H >= 2n && D <= 2n * K && scale > 0n, "scalar bounds: " + where);
  requireTest(costs.length === X.length && new Set(X).size === X.length, "factors: " + where);
  requireTest([rate, ...costs].every(a => a * (H - 1n) >= 2n * scale), "price floors: " + where);

  const special = BigInt(Math.max(2097153, Math.min(row.H, 6 * row.z - 1)));
  const budget = costs.reduce((sum, a) => sum + a, BigInt(c) * rate);
  requireTest(strictUnitSum([[1n, special], [8n, 3n * ((1n << e) - 2n)], [budget, scale],
                            [D, 2n * K], [1n, 1n << 100n]]), "total budget: " + where);
  for (let k = 0n; k < e; k++) {
    const q = (1n << k) - 1n;
    stats.exponents++;
    requireTest(q < z || !isPrime(q) || excluded(q), "Mersenne prime: " + where);
  }

  const lower = BigInt(Math.min(b + 1, row.z));
  const upper = BigInt(Math.max(row.z - 1, row.H));
  const children = [];
  for (let mask = 0; mask < 2 ** X.length; mask++) {
    const selected = X.map((_, i) => (mask & (1 << i)) !== 0);
    const product = X.reduce((p, f, i) => selected[i] ? p * BigInt(f) : p, 1n);
    const cost = costs.reduce((s, a, i) => selected[i] ? s + a : s, 0n);
    for (let j = 0; j <= c + 1; j++) {
      const factor = 3n ** BigInt(j) * product;
      const test = 2n * factor - 1n;
      stats.congruence_inputs++;
      if (j && lower <= test && test <= upper && test % 2097152n === 1n) {
        stats.congruence_primality_tests++;
        requireTest(!isPrime(test), "congruence prime: " + where);
      }
      if (j > c) continue;
      for (let power = 1n; power <= H + 1n; power *= 2n) {
        const q = power * factor - 1n;
        stats.price_inputs++;
        if (power > 1n && z <= q && q <= H && (j !== 0 || mask !== 0) && isPrime(q)) {
          stats.priced_primes++;
          requireTest((BigInt(j) * rate + cost) * (q - 1n) >= 2n * scale, "prime price: " + where);
        }
      }
      for (let power = 1n; power <= z + 1n; power *= 2n) {
        const q = power * factor - 1n;
        stats.successor_inputs++;
        if (power > 1n && BigInt(b) < q && q < z && isPrime(q) && !excluded(q)) {
          const remaining = X.filter((_, i) => !selected[i]);
          remaining.push(Number(q));
          remaining.sort((a, d) => a - d);
          children.push({ level: level - 1, b: Number(q), c: c - j,
                          D: String(D * power), X: remaining });
        }
      }
    }
  }
  const actual = children.map(key).sort();
  const recorded = row.children.map(key).sort();
  requireTest(JSON.stringify(actual) === JSON.stringify(recorded), "complete successor list: " + where);
  return children;
}

function checkFamily(rows, level, prime) {
  const registry = new Map(rows.map(row => [key(row.state), row]));
  const root = rows.find(r => r.state.level === level && r.state.b === prime);
  requireTest(root !== undefined, "missing root " + prime);
  const pending = [root];
  const seen = new Set();
  const stats = { level, prime, states: 0, edges: 0, exponents: 0, price_inputs: 0,
                  priced_primes: 0, successor_inputs: 0, congruence_inputs: 0,
                  congruence_primality_tests: 0, largest_horizon: 0 };
  while (pending.length) {
    const { state, witness } = pending.pop();
    if (seen.has(key(state))) continue;
    seen.add(key(state));
    stats.states++;
    stats.largest_horizon = Math.max(stats.largest_horizon, witness.H);
    const children = checkRow(state, witness, stats);
    stats.edges += children.length;
    for (const child of children) {
      const row = registry.get(key(child));
      requireTest(row !== undefined, "witness family is open at " + key(child));
      pending.push(row);
    }
  }
  return stats;
}

function checkAll(outer, continuation) {
  return [[outer, 45, 71], [outer, 45, 103], [continuation, 44, 103],
          [continuation, 44, 113], [continuation, 44, 127]].map(args => checkFamily(...args));
}

export { checkAll };

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv.length !== 4) {
    throw new Error("Usage: node replay-short.mjs ROOT-AND-FOUR-CLOSED-CHILDREN.json PRIME47-TRACE.json");
  }
  const read = path => JSON.parse(fs.readFileSync(path, "utf8"));
  console.log(JSON.stringify(checkAll(read(process.argv[2]).complete_child_witnesses,
                                     read(process.argv[3]).sibling_rows), null, 2));
}
