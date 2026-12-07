/**
 * Bound horizontal coverage for all stationary vertical periods 1..limit.
 * Run Node without dependencies: node exclude-stationary.mjs [limit].
 */
const smallPrimeLimit = 2000000;

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function modularPower(base, exponent, p) {
  let answer = 1;
  while (exponent) {
    if (exponent % 2) answer = answer * base % p;
    base = base * base % p;
    exponent = Math.floor(exponent / 2);
  }
  return answer;
}

function smallOrders(limit) {
  // All products of residues below two million are exactly representable.
  const factor = new Int32Array(smallPrimeLimit + 1);
  for (let p = 2; p*p <= smallPrimeLimit; p++) {
    if (factor[p]) continue;
    for (let n = p*p; n <= smallPrimeLimit; n += p) if (!factor[n]) factor[n] = p;
  }
  const byPeriod = Array.from({length: limit + 1}, () => []);
  for (let p = 5; p <= smallPrimeLimit; p += 2) {
    if (factor[p]) continue;
    const primes = [];
    for (let n = p - 1; n > 1;) {
      const q = factor[n] || n;
      primes.push(q);
      while (n % q === 0) n /= q;
    }
    function order(base) {
      let n = p - 1;
      for (const q of primes) {
        while (n % q === 0 && modularPower(base, n / q, p) === 1) n /= q;
      }
      return n;
    }
    const vertical = order(3);
    if (vertical > limit) continue;
    const row = {p, e: order(2)};
    for (let d = vertical; d <= limit; d += vertical) byPeriod[d].push(row);
  }
  return byPeriod;
}

function maxFactorCount(value, smallBound) {
  let count = 0;
  const lower = BigInt(smallBound + 1);
  while (value >= lower) {
    value /= lower;
    count++;
  }
  return count;
}

function possibleOrders(value, known, cutoff, smallBound = smallPrimeLimit) {
  let residual = value;
  while (residual % 2n === 0n) residual /= 2n;
  const orders = [];
  for (const {p, e} of known) {
    orders.push(e);
    const q = BigInt(p);
    while (residual % q === 0n) residual /= q;
  }
  let residue = 1n;
  for (let e = 1; e <= cutoff && residual > 1n; e++) {
    residue = 2n * residue % residual;
    const extracted = gcd(residual, residue - 1n);
    if (extracted === 1n) continue;
    for (let i = 0; i < maxFactorCount(extracted, smallBound); i++) orders.push(e);
    for (;;) {
      const repeated = gcd(residual, extracted);
      if (repeated === 1n) break;
      residual /= repeated;
    }
    residue %= residual;
  }
  orders.sort((a,b) => a-b);
  return {orders, unclassified: maxFactorCount(residual, smallBound), cutoff};
}

function coarseBound(profile, phaseCount) {
  const {orders, unclassified, cutoff} = profile;
  const fixed = orders.slice(0, phaseCount);
  const L = fixed.reduce((a,b) => a / gcd(a,b) * b, 1);
  const remaining = new Map();
  for (const e of orders.slice(phaseCount)) remaining.set(e, 1 + (remaining.get(e) || 0));
  const scale = [...remaining.keys(), cutoff + 1]
    .map(BigInt).reduce((a,b) => a / gcd(a,b) * b, 1n);
  const denominator = BigInt(L) * scale;
  const tail = BigInt(unclassified) * (denominator / BigInt(cutoff + 1));
  const categories = [...remaining].map(([e,count]) => {
    const g = gcd(L,e);
    return {g, count, slots: e/g, weight: BigInt(g) * scale / BigInt(e)};
  });
  const gs = [...new Set(categories.map(c => c.g))];
  const bins = new Map(gs.map(g => [g, new Uint32Array(g)]));
  const occupied = new Uint8Array(L);
  let maximum = 0n;
  function evaluate() {
    for (const counts of bins.values()) counts.fill(0);
    let covered = 0;
    for (let k = 0; k < L; k++) {
      if (occupied[k]) { covered++; continue; }
      for (const g of gs) bins.get(g)[k%g]++;
    }
    let value = tail + BigInt(covered) * scale;
    for (const {g, count, slots, weight} of categories) {
      const counts = bins.get(g);
      let hits = 0;
      if (count === 1) {
        for (const n of counts) if (n > hits) hits = n;
      } else {
        const sorted = Array.from(counts).sort((a,b) => b-a);
        for (let i = 0; i < count; i++) hits += sorted[Math.floor(i/slots)] || 0;
      }
      value += BigInt(hits) * weight;
    }
    if (value > maximum) maximum = value;
  }
  function search(i, previousPeriod) {
    if (i === fixed.length) { evaluate(); return; }
    const e = fixed[i], g = gcd(previousPeriod,e);
    // Translation by previousPeriod preserves earlier classes.
    for (let r = 0; r < g; r++) {
      for (let k = r; k < L; k += e) occupied[k]++;
      search(i + 1, previousPeriod / g * e);
      for (let k = r; k < L; k += e) occupied[k]--;
    }
  }
  search(0,1);
  return {numerator: maximum, denominator};
}

function check(limit) {
  const byPeriod = smallOrders(limit);
  let worst = {numerator: 0n, denominator: 1n}, worstD = 0;
  let unresolved = [];
  for (let d = 1; d <= limit; d++) {
    let result;
    for (const [cutoff, depths] of [[360,[0,3,5]], [4096,[5,6]], [8192,[7]]]) {
      const profile = possibleOrders(3n ** BigInt(d) - 1n, byPeriod[d], cutoff);
      for (const depth of depths) {
        result = coarseBound(profile, depth);
        if (result.numerator < result.denominator) break;
      }
      if (result.numerator < result.denominator) break;
    }
    if (result.numerator >= result.denominator) { unresolved.push(d); continue; }
    if (result.numerator * worst.denominator > worst.numerator * result.denominator) {
      worst = result; worstD = d;
    }
  }
  const factor = gcd(worst.numerator, worst.denominator);
  return {limit, excluded: limit - unresolved.length, unresolved, worstD,
    largestCertifiedUpperBound: (worst.numerator/factor) + "/" + (worst.denominator/factor)};
}

export {coarseBound, possibleOrders};

if (process.argv[1]?.endsWith("exclude-stationary.mjs")) {
  const limit = Number(process.argv[2] || 719);
  if (!Number.isSafeInteger(limit) || limit < 1 || limit > 1200) throw Error("limit must be 1..1200");
  const receipt = check(limit);
  console.log(JSON.stringify(receipt, null, 2));
  if (receipt.unresolved.length) process.exitCode = 1;
}
