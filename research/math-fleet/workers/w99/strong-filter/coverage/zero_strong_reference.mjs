/** Independently evaluate the literal SevenHighStrong definitions over the archived slices. */
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';
import { gunzipSync } from 'node:zlib';
import { createHash } from 'node:crypto';

const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');
const powersOfThree = Array.from({ length: 8 }, (_, j) => 3n ** BigInt(j));
const power256 = 2n ** 256n;
const isSeed = (prime) => prime % 3n === 2n && prime % (2n ** 21n) === 1n;
const min = (a, b) => a < b ? a : b;

function thresholdTable(sourceLine) {
  const expression = sourceLine.slice(sourceLine.indexOf(':=') + 2);
  const tokens = expression.match(/if|then|else|\d+/g);
  let position = 0;
  function parse() {
    const token = tokens[position++];
    if (token !== 'if') return BigInt(token);
    const boundary = BigInt(tokens[position++]);
    if (tokens[position++] !== 'then') throw Error('Malformed hint table');
    const left = parse();
    if (tokens[position++] !== 'else') throw Error('Malformed hint table');
    return [boundary, left, parse()];
  }
  const root = parse();
  if (position !== tokens.length) throw Error('Trailing hint table input');
  return (value) => {
    let branch = root;
    while (Array.isArray(branch)) branch = value < branch[0] ? branch[1] : branch[2];
    return branch;
  };
}

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function modPower(base, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent & 1n) result = result * base % modulus;
    base = base * base % modulus;
    exponent >>= 1n;
  }
  return result;
}

function cached(test) {
  const records = new Map();
  return (value) => {
    if (records.has(value)) return records.get(value);
    if (records.size > 240000) records.clear();
    const result = test(value);
    records.set(value, result);
    return result;
  };
}

function makeScreens(lean) {
  const lines = lean.split('\n');
  const hints = thresholdTable(lines.find(line => line.startsWith('def hints (')));
  const retry = thresholdTable(lines.find(line => line.startsWith('def retry (')));
  const primorialLine = lines.find(line => line.startsWith('  let g := Nat.gcd v '));
  const primorial = BigInt(primorialLine.match(/\d+/)[0]);
  const preliminary = cached(prime => {
    const g = gcd(prime, primorial);
    const h = g === 1n ? gcd(prime, hints(prime % 257n)) : g;
    const divisor = h === prime ? retry(prime) : h;
    return 1n < divisor && divisor < prime && prime % divisor === 0n;
  });
  const fermat = cached(prime => [2n, 3n, 5n].some(base =>
    base < prime && modPower(base, prime - 1n, prime) !== 1n));
  return { preliminary, fermat };
}

function subsetProducts(anchors, top) {
  const products = [1n];
  for (const anchor of anchors.toReversed()) {
    const upper = top / anchor;
    const length = products.length;
    for (let i = 0; i < length; i++) {
      if (products[i] <= upper) products.push(products[i] * anchor);
    }
  }
  return products;
}

function candidatePool(state, lower, upper, preliminary) {
  if (upper <= lower || state.threshold === null) return [];
  const roots = [];
  function consider(prime) {
    if (prime >= lower && prime !== 3n && prime > state.threshold &&
        !state.support.includes(prime) && !preliminary(prime)) roots.push(prime);
  }
  for (const threePower of state.allowed) {
    const free = state.hasSeed || threePower * state.successors % 2187n !== 0n;
    for (const subset of subsetProducts(state.anchors, upper / threePower)) {
      const weight = threePower * subset;
      if (!free) {
        const prime = 2n * weight - 1n;
        if (lower <= prime && prime < upper && isSeed(prime)) consider(prime);
        continue;
      }
      // Lean uses log2 0 = 0. bitLength(0) = 1 gives the required log2+1.
      const start = (lower / weight).toString(2).length;
      const end = (upper / weight).toString(2).length;
      for (let exponent = start; exponent < end; exponent++) {
        consider((1n << BigInt(exponent)) * weight - 1n);
      }
    }
  }
  return roots;
}

function strongBound(state, roots, lower, upper) {
  const weights = state.anchors.map(() => upper);
  let three = upper;
  let two = upper;
  for (const prime of roots) {
    let anchored = false;
    for (const [index, anchor] of state.anchors.entries()) {
      if ((prime + 1n) % anchor === 0n) {
        anchored = true;
        weights[index] = min(weights[index], prime);
      }
    }
    if (anchored) continue;
    if ((prime + 1n) % 3n === 0n) three = min(three, prime);
    else two = min(two, prime);
  }
  const numerator = weights.reduce((a, w) => a * (w + 1n), 1n) *
    (2n * (three + 1n)) ** state.capacity;
  const denominator = weights.reduce((a, w) => a * (w - 1n), 1n) *
    (2n * three - 1n) ** state.capacity;
  const left = (power256 + 1n) * 2188n * state.successors * numerator * 3n * (two + 1n);
  const right = 2n * power256 * 2187n * state.product * denominator * (3n * two - 5n);
  return 5n <= lower && lower <= upper && left < right;
}

function classify(support, frontier, lower, screens) {
  const upper = 16n * lower;
  const product = support.reduce((a, p) => a * p, 1n);
  const successors = support.reduce((a, p) => a * (p + 1n), 1n);
  const anchors = support.filter(c => c !== 547n && support.every(p => (p + 1n) % c !== 0n));
  const hasSeed = support.some(isSeed);
  const allowed = powersOfThree.filter(t => t * successors % 6561n !== 0n);
  const capacity = BigInt(Math.max(0, allowed.length - 1 - Number(!hasSeed)));
  // The strict upper arithmetic screen is p*(4374*product-2188*successors) > 2188*successors.
  const difference = 4374n * product - 2188n * successors;
  const threshold = difference > 0n ? 2188n * successors / difference : null;
  const state = { support, product, successors, anchors, hasSeed, allowed, capacity, threshold };
  const guardPool = candidatePool(state, lower, upper, screens.preliminary);
  const branchPool = candidatePool(state, frontier, lower, screens.preliminary);
  const broadGuard = strongBound(state, guardPool, lower, upper);
  const actualGuard = strongBound(state, guardPool.filter(p => !screens.fermat(p)), lower, upper);
  const broadClear = branchPool.length === 0;
  const actualClear = branchPool.every(screens.fermat);
  if ((broadGuard && !actualGuard) || (broadClear && !actualClear)) throw Error('Monotonicity');
  return Number(broadGuard) + 2 * Number(actualGuard) + 4 * Number(broadClear) +
    8 * Number(actualClear) + 16 * Number(frontier === lower);
}

function* fields(bytes) {
  let value = 0n;
  let shift = 0n;
  for (const item of bytes) {
    value += BigInt(item & 127) << shift;
    if (item & 128) shift += 7n;
    else { yield value; value = 0n; shift = 0n; }
  }
  if (shift) throw Error('Partial varint');
}

const [evidence, output, seed, mode = 'leaves'] = process.argv.slice(2);
if (!evidence || !output || !['38393', '590550'].includes(seed) || !['leaves','all'].includes(mode)) {
  throw Error('Usage: node zero_strong_reference.mjs evidence output 38393|590550 [leaves|all]');
}
const read = name => readFileSync(join(evidence, name));
const metadata = JSON.parse(read('region-cache/meta.json')).scopes[seed];
function stream(name, digest) {
  const data = gunzipSync(read('region-cache/' + name + '-' + seed + '.gz'));
  if (sha256(data) !== digest) throw Error('Archived slice hash mismatch');
  return fields(data);
}
const topology = stream('scope', metadata.sha256);
const cutoffs = stream('cutoffs', metadata.cutoff_sha256);
const scope = JSON.parse(gunzipSync(read('older-consensus-42.json.gz'))).scopes[seed];
const cuts = new Set(scope.first_prefixes.map(point => point.id));
const canonical = read('ResidualLeaves.lean').toString();
if (sha256(canonical) !== 'cf5dde02af0569a68b98a992f2fa4290b043c06315b33274e751b693e95c2074') {
  throw Error('Canonical data hash mismatch');
}
const screens = makeScreens(canonical);
const fixed = [31n,19n,13n,11n,7n,5n,23n,137n,547n];
const path = [], rows = [], histogram = Array(32).fill(0);
let index = 0, ignoredDepth = -1, count = 0, residual = 0, leaves = 0;
for (const difference of topology) {
  index += Number(difference);
  const depth = Number(topology.next().value);
  const prime = topology.next().value;
  const degree = Number(topology.next().value);
  const frontier = prime + 1n;
  const lower = frontier + cutoffs.next().value;
  if (count++ === 0 && index !== Number(seed)) throw Error('Root disagreement');
  path.length = depth;
  path.push(prime);
  if (ignoredDepth >= 0 && depth <= ignoredDepth) ignoredDepth = -1;
  if (cuts.has(index)) ignoredDepth = depth;
  if (ignoredDepth >= 0) continue;
  residual++;
  if (degree === 0) leaves++;
  if (mode === 'leaves' && degree !== 0) continue;
  const flags = classify(path.toReversed().concat(fixed), frontier, lower, screens);
  histogram[flags]++;
  rows.push(index + ' ' + flags + '\n');
}
if (!cutoffs.next().done || count !== scope.stats.states ||
    residual !== scope.stats.remaining_states || leaves !== scope.stats.remaining_leaves) {
  throw Error('Population disagreement');
}
mkdirSync(output, { recursive: true });
const prefix = join(output, mode + '-' + seed);
const trace = rows.join('');
writeFileSync(prefix + '.tsv', trace);
console.log(JSON.stringify({ root: seed, residual, leaves, population: rows.length,
                             histogram, rows_sha256: sha256(trace) }));
