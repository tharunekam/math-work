// Exact certificate for a conditional branch of Erdos 1052. Node.js >= 18.
const LIMIT = 1_000_000_000_000;
const BRANCH_LIMIT = 10_000_000;
const TAIL_NUM = 7n;
const TAIL_DEN = 125_000_000n;
const ceilDiv = (n, d) => (n + d - 1n) / d;

function check(condition, message) {
  if (!condition) throw Error(message);
}

function ordinaryPrimes(limit) {
  const trialLimit = Math.floor(Math.sqrt(limit));
  const composite = new Uint8Array(trialLimit + 1);
  const trialPrimes = [];
  for (let p = 2; p <= trialLimit; p++) {
    if (composite[p]) continue;
    trialPrimes.push(p);
    for (let k = p * p; k <= trialLimit; k += p) composite[k] = 1;
  }
  function isPrime(q) {
    for (const p of trialPrimes) {
      if (p * p > q) break;
      if (q % p === 0) return false;
    }
    return true;
  }

  const children = new Map([[7, []], [13, [7]]]);
  const queue = [13];
  const previous = [];
  const maxProduct = Math.floor((limit + 1) / 2);

  function compatible(root, firstChildren) {
    const pending = [root];
    const seen = new Set();
    const owners = new Map([[3, 5], [5, 2], [7, 13]]);
    let numerator = 1n, denominator = 1n;
    while (pending.length) {
      const q = pending.pop();
      if (seen.has(q)) continue;
      seen.add(q);
      if (q !== 7 && q !== 13) {
        numerator *= BigInt(q + 1);
        denominator *= BigInt(q);
        if (64n * numerator >= 65n * denominator) return false;
      }
      for (const r of q === root ? firstChildren : children.get(q)) {
        if (owners.has(r) && owners.get(r) !== q) return false;
        owners.set(r, q);
        pending.push(r);
      }
    }
    return true;
  }

  function emit(product, factors) {
    for (let v = product; v <= maxProduct; v *= 53) {
      for (let z = 2 * v; z <= limit + 1; z *= 2) {
        const q = z - 1;
        if (q <= 64 || q % 3 !== 1 || q % 5 === 4 || q % 7 === 6) continue;
        if (!isPrime(q) || !compatible(q, factors)) continue;
        check(!children.has(q), 'duplicate prime');
        children.set(q, factors.slice());
        queue.push(q);
      }
    }
  }
  function subsets(product, start, factors) {
    emit(product, factors);
    for (let i = start; i < previous.length; i++) {
      const p = previous[i];
      if (p > Math.floor(maxProduct / product)) break;
      factors.push(p);
      subsets(product * p, i + 1, factors);
      factors.pop();
    }
  }

  emit(1, []);
  for (let i = 0; i < queue.length; i++) {
    const q = queue[i];
    if (q <= maxProduct) subsets(q, 0, [q]);
    previous.push(q);
    previous.sort((a, b) => a - b);
  }
  const primes = [...children.keys()].filter(p => p !== 7).sort((a, b) => a - b);
  return {primes, children};
}

// Bound the mass of large permitted primes, allowing the entire finite candidate set.
function tailCertificate(primes) {
  const scale = 1n << 90n;
  let totalUpper = ceilDiv(scale * 5671n, 8424n);
  for (const p of primes) totalUpper = ceilDiv(totalUpper * BigInt(p + 1), BigInt(p));
  let smallLower = 0n, subsets = 0, terms = 0;
  function visit(product, start) {
    subsets++;
    for (let b = 0, v = product; 2 * v <= LIMIT + 1; b++, v *= 53) {
      for (let a = 1, z = 2 * v; z <= LIMIT + 1; a++, z *= 2) {
        if ((a + b) % 2 === 0) continue;
        terms++;
        smallLower += scale / BigInt(z);
      }
    }
    for (let i = start; i < primes.length; i++) {
      const p = primes[i];
      if (p > Math.floor((LIMIT + 1) / (2 * product))) break;
      visit(product * p, i + 1);
    }
  }
  visit(1, 0);
  const missing = totalUpper - smallLower;
  const Y = BigInt(LIMIT);
  const slack = TAIL_NUM * Y * scale * (TAIL_DEN - TAIL_NUM)
    - (Y + 1n) * TAIL_DEN * (missing * (TAIL_DEN - TAIL_NUM) + totalUpper * TAIL_NUM);
  check(slack > 0n, 'large-prime induction bound failed');
  return {scale: String(scale), subsets, terms, totalUpper: String(totalUpper),
    smallLower: String(smallLower), missingUpper: String(missing), inductionSlack: String(slack)};
}

// Each profile is the transitive set of required ordinary primes and its supply map.
function profiles(primes, children) {
  const table = new Map();
  for (const q of [7, ...primes]) {
    const support = new Set([q]), owners = new Map();
    for (const r of children.get(q)) {
      owners.set(r, q);
      for (const v of table.get(r).support) support.add(v);
      for (const [v, supplier] of table.get(r).owners) owners.set(v, supplier);
    }
    table.set(q, {support, owners});
  }
  return table;
}

function consistent(a, b) {
  for (const [p, owner] of a) if (b.has(p) && b.get(p) !== owner) return false;
  return true;
}

function product(support) {
  let n = 1n, d = 1n;
  for (const q of support) if (q !== 7 && q !== 13) {
    n *= BigInt(q + 1);
    d *= BigInt(q);
  }
  return [n, d];
}

function certifyCase(primes, table, required, forbidden) {
  const fixed = new Set([7, 13]);
  const owners = new Map([[3, 5], [5, 2], [7, 13]]);
  const banned = new Set(forbidden);
  for (const q of required) {
    const profile = table.get(q);
    check(profile && consistent(owners, profile.owners), 'inconsistent required profile');
    for (const p of profile.support) fixed.add(p);
    for (const [r, supplier] of profile.owners) owners.set(r, supplier);
  }
  // All cases in this certificate start with consistent fixed and forbidden sets.
  check([...fixed].every(p => !banned.has(p)), 'a required divisor is forbidden');
  const candidates = primes.filter(q => {
    const profile = table.get(q);
    if (fixed.has(q) || [...profile.support].some(p => banned.has(p))) return false;
    if (!consistent(owners, profile.owners)) return false;
    const [n, d] = product(new Set([...fixed, ...profile.support]));
    return 64n * n < 65n * d;
  });

  const dependents = new Map(), conflicts = new Map();
  for (const q of candidates) {
    if (q > BRANCH_LIMIT) break;
    dependents.set(q, new Set(candidates.filter(r => table.get(r).support.has(q))));
    conflicts.set(q, new Set(candidates.filter(r => !consistent(table.get(q).owners, table.get(r).owners))));
  }

  const scale = 1n << 100n;
  const a = 1n << 64n, e = 53n ** 16n;
  const lowerNum = 65n * a * e, lowerDen = 64n * (a + 1n) * (e + 1n);
  let nodes = 0, over = 0, under = 0, unresolved = 0, closestUnder = 0n;
  function search(remaining, n, d) {
    nodes++;
    if (64n * n >= 65n * d) { over++; return; }
    let upper = ceilDiv(scale * n, d);
    for (const q of remaining) upper = ceilDiv(upper * BigInt(q + 1), BigInt(q));
    upper = ceilDiv(upper * TAIL_DEN, TAIL_DEN - TAIL_NUM);
    if (upper * lowerDen < scale * lowerNum) {
      under++;
      if (upper > closestUnder) closestUnder = upper;
      return;
    }
    const [q, ...rest] = remaining;
    if (q === undefined || q > BRANCH_LIMIT) { unresolved++; return; }
    search(rest.filter(r => !dependents.get(q).has(r)), n, d);
    search(rest.filter(r => !conflicts.get(q).has(r)), n * BigInt(q + 1), d * BigInt(q));
  }

  const [n, d] = product(fixed);
  search(candidates, n, d);
  check(!unresolved && under + over === (nodes + 1) / 2, 'unproved branch');
  return {required, forbidden, nodes, over, under, unresolved,
    closestUnderUpper100: String(closestUnder), lowerFloor100: String(scale * lowerNum / lowerDen)};
}

const {primes, children} = ordinaryPrimes(LIMIT);
if (typeof process !== 'undefined' && process.argv.includes('--primes')) {
  console.log(primes.join('\n'));
} else {
  check(primes.length === 1513, 'unexpected candidate count');
  const table = profiles(primes, children);
  const cases = [
    [[], [127]], [[], [211]], [[], [421]],
    [[], [3301, 3391]], [[3301, 3391], []],
    [[], [6781, 8191]], [[6781, 8191], []],
    ...[127, 211, 421, 13567, 53887, 524287].map(q => [[6781], [q]])
  ];
  const report = {
    primeLimit: LIMIT, decisionLimit: BRANCH_LIMIT, finitePrimeCountIncluding13: primes.length,
    reciprocalTail: {numerator: String(TAIL_NUM), denominator: String(TAIL_DEN)},
    tail: tailCertificate(primes), cases: cases.map(([req, ban]) => certifyCase(primes, table, req, ban))
  };
  console.log(JSON.stringify(report, null, 2));
}
