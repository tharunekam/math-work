"use strict";

const packet = require("./certificates.json");
function check(condition, message) {
  if (!condition) throw new Error(message);
}
function powerMod(a, k, n) {
  let value = 1n;
  a = BigInt(a); k = BigInt(k); n = BigInt(n);
  while (k) {
    if (k & 1n) value = value * a % n;
    a = a * a % n;
    k >>= 1n;
  }
  return value;
}
function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a < 0n ? -a : a;
}
function verify(data) {
  const proven = new Set([2]);
  function prime(q) {
    if (proven.has(q)) return;
    check(Number.isSafeInteger(q) && q > 2 && q%2 === 1, "invalid prime input");
    const row = data.primes[q], Q = BigInt(q);
    check(row && row.base > 1 && row.base < q, "missing witness for " + q);
    let product = 1n;
    const seen = new Set();
    for (const [r,e] of row.factors) {
      check(r < q && !seen.has(r) && Number.isSafeInteger(e) && e > 0, "factorization");
      prime(r);
      product *= BigInt(r) ** BigInt(e);
      seen.add(r);
    }
    check(product === Q-1n && powerMod(row.base,product,Q) === 1n, "Lucas power");
    for (const r of seen) {
      const value = powerMod(row.base,product/BigInt(r),Q);
      check(gcd(value-1n,Q) === 1n, "Lucas gcd");
    }
    proven.add(q);
  }
  for (const q of Object.keys(data.primes)) prime(Number(q));
  const sets = new Map(), chains = [];
  for (const {p,seeds,edges,donors,recipient} of data.obstructions) {
    prime(p);
    const forced = new Set(), exceptional = new Set([recipient]);
    prime(recipient);
    for (const q of seeds) {
      prime(q);
      check(powerMod(4,3*p,q) === BigInt(q-1), "binary root " + q);
      forced.add(q);
    }
    for (const [q,r] of edges) {
      prime(r);
      check(forced.has(q) && (BigInt(q)+1n)%BigInt(r) === 0n, "ordinary successor");
      exceptional.add(q);
      forced.add(r);
    }
    check(donors.length === 1 || donors.length === 2, "square or pair");
    check(new Set(donors).size === donors.length, "distinct donors");
    const divisor = BigInt(recipient) ** BigInt(3-donors.length);
    for (const q of donors) {
      check(forced.has(q) && (BigInt(q)+1n)%divisor === 0n, "square witness");
      exceptional.add(q);
    }
    if (!sets.has(p)) sets.set(p, []);
    sets.get(p).push(exceptional);
    chains.push({p,seeds,exceptional:[...exceptional].sort((a,b)=>a-b)});
  }
  check(sets.size === 2, "residual prime count");
  for (const p of [2657,3761]) {
    const pair = sets.get(p);
    check(pair && pair.length === 2 && [...pair[0]].every(r=>!pair[1].has(r)), "disjointness");
  }
  const minima = [];
  for (const [p,bound,expected] of [[2657,159421,[159421]],[3761,781505713,[91211773,781505713]]]) {
    const hits = [];
    let count = 0;
    for (let q=4*p+1; q<=bound; q+=4*p) {
      count++;
      if (powerMod(4,3*p,q) === BigInt(q-1)) hits.push(q);
    }
    check(JSON.stringify(hits) === JSON.stringify(expected), "least nontrivial divisor");
    minima.push({p,checked:count,through:bound,hits});
  }
  return {certifiedPrimes:proven.size,chains,minima};
}
if (require.main === module) console.log(JSON.stringify(verify(packet),null,2));
