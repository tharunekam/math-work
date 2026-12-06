import { readFileSync } from 'node:fs';
import { gunzipSync } from 'node:zlib';
import { pathToFileURL } from 'node:url';
import { createHash } from 'node:crypto';
import verifier from '../../../zero/direct/verify_847.cjs';

// TheBarLab's registered c=0 rule and W114's exact boundary inventory.
// One- and two-factor sets are charged at their first possible prime. For a
// set containing at least three factors, each f contributes at least one
// third of 2/(q-1), using the other two smallest available factors and q>b.
// Proposals exit only after the original full subset checker accepts them.
export function pricingRule(arithmetic) {
  const denominator = 1n << 112n;
  const unit100 = 1n << 100n;
  const ceil = (a, b) => (a + b - 1n) / b;
  const max = (a, b) => a > b ? a : b;
  const sum = values => values.reduce((a, b) => a + b, 0n);

  function firstCharge(product, cutoff, horizon) {
    let value = 2n * product;
    while (value < cutoff + 1n) value *= 2n;
    while (value <= horizon + 1n) {
      if (!arithmetic.comp(value - 1n)) return ceil(2n * denominator, value - 2n);
      value *= 2n;
    }
    return 0n;
  }

  function fillPairs(initial, constraints) {
    let smallest, selected;
    for (let strategy = 0; strategy < 4; ++strategy) {
      const prices = initial.slice();
      for (let round = 0; round < 8; ++round) {
        const gaps = constraints.map(({i, j, rhs}) => rhs - prices[i] - prices[j]);
        const largest = gaps.reduce((v, x) => max(v, x), 0n);
        if (!largest) break;
        const {i, j} = constraints[gaps.indexOf(largest)];
        const degree = h => gaps.filter((gap, k) => gap > 0n &&
          (constraints[k].i === h || constraints[k].j === h)).length;
        const a = degree(i), b = degree(j);
        let first;
        if (strategy === 0) first = ceil(largest, 2n);
        if (strategy === 1) first = a >= b ? largest : 0n;
        if (strategy === 2) first = prices[i] >= prices[j] ? largest : 0n;
        if (strategy === 3) first = ceil(largest * BigInt(a), BigInt(a + b));
        prices[i] += first;
        prices[j] += largest - first;
      }
      for (const {i, j, rhs} of constraints) {
        const gap = rhs - prices[i] - prices[j];
        if (gap > 0n) prices[i] += gap;
      }
      const total = sum(prices);
      if (smallest === undefined || total < smallest) {
        selected = prices;
        smallest = total;
      }
    }
    return selected;
  }

  function tryPrices(state, scale) {
    const b = BigInt(state.b), z = b + 1n, D = BigInt(state.D);
    const xs = state.X.map(BigInt);
    const K = 3n * xs.reduce((v, x) => v * x, 1n);
    if (D >= 2n * K) return {type: 'base'};
    const H = z * scale;
    const exponent = [7n, 13n, 17n, 19n, 31n, 61n, 89n].find(e => (1n << e) - 1n >= z);
    const V = 3n * ((1n << exponent) - 2n);
    const T = max(2097153n, H < 6n * z - 1n ? H : 6n * z - 1n);
    const floor = ceil(2n * denominator, H - 1n);
    const initial = xs.map((f, i) => {
      const others = xs.filter((_, j) => i !== j).sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
      let price = max(floor, firstCharge(f, z, H));
      if (others.length >= 2) {
        const lower = max(b, 2n * f * others[0] * others[1] - 2n);
        price = max(price, ceil(2n * denominator, 3n * lower));
      }
      return price;
    });
    const constraints = [];
    for (let i = 0; i < xs.length; ++i) {
      for (let j = i + 1; j < xs.length; ++j) {
        const rhs = firstCharge(xs[i] * xs[j], z, H);
        if (rhs) constraints.push({i, j, rhs});
      }
    }
    const prices = fillPairs(initial, constraints);
    const common = T * V * denominator;
    const numerator = (V + 8n * T) * denominator + sum(prices) * T * V;
    if (2n * K * unit100 * numerator + D * common * unit100 + 2n * K * common >=
        2n * K * unit100 * common) return null;
    // The original implementation enumerates all subset sizes independently.
    const invalid = arithmetic.price(b, D, xs, z, H, denominator, prices);
    if (invalid) {
      if (String(invalid).startsWith('congruence')) return null;
      throw Error('Original arithmetic rejected proposed prices at ' + b + ': ' + invalid);
    }
    if (arithmetic.successor(b, D, xs, z).length) throw Error('Unexpected successor');
    return {type: 'bound', H: String(H), M: String(denominator), prices: prices.map(String),
      e: String(exponent), z: String(z)};
  }

  return tryPrices;
}

export function evaluateBoundaries(records, arithmetic) {
  const tryPrices = pricingRule(arithmetic);
  const scales = [1n, 4n, 16n, 64n, 256n, 1024n, 4096n, 16384n, 65536n, 262144n];
  const found = [], stats = {base: 0, single_bound: 0, multi_bound: 0, saved_nodes: 0, unclosed: 0};
  for (const [index, row] of records.entries()) {
    let result;
    for (const scale of scales) {
      result = tryPrices(row.state, scale);
      if (result) break;
    }
    if (!result) { ++stats.unclosed; continue; }
    if (result.type === 'base') { ++stats.base; continue; }
    if (row.rows === 1) ++stats.single_bound;
    else { ++stats.multi_bound; stats.saved_nodes += row.rows - 1; }
    found.push({index, original_rows: row.rows, state: row.state, ...result});
  }
  return {stats, found, metrics: arithmetic.metrics};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv.length !== 4) {
    throw Error('Usage: node scan.mjs ORIGINAL_47_BOUNDARIES.jsonl.gz CORRECTED_COMPLETE_SOURCE.lean');
  }
  const input = readFileSync(process.argv[2]);
  const source = readFileSync(process.argv[3]);
  const blob = data => createHash('sha1').update('blob ' + data.length + '\0').update(data).digest('hex');
  if (blob(input) !== '350c28f5c300e217bc5a2e1af6e0a35f9ad192ca' ||
      blob(source) !== '1b3985e50498631e397e37f39416d84b1b78d6ef') throw Error('Input revision mismatch');
  const records = gunzipSync(input).toString('utf8').trim().split('\n').map(line => JSON.parse(line));
  const out = evaluateBoundaries(records, verifier.arithmetic(source.toString('utf8')));
  console.log(JSON.stringify({
    stats: out.stats, metrics: out.metrics, multi: out.found.filter(row => row.original_rows > 1),
    all_proposals_sha256: createHash('sha256').update(JSON.stringify(out.found)).digest('hex'),
  }, null, 2));
}
