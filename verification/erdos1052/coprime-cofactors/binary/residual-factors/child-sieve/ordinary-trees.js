"use strict";

// Generate the complete ordinary successor trees subject to the given fixed suppliers.
// Integers in the generator stay below 2^53. Discard oversize products before using them.
function buildCatalog(bound, minimum, anchors) {
  const limit = Math.floor(Math.sqrt(bound));
  const composite = new Uint8Array(limit + 1);
  const primes = [];
  for (let p = 2; p <= limit; p++) {
    if (composite[p]) continue;
    primes.push(p);
    for (let j = p * p; j <= limit; j += p) composite[j] = 1;
  }
  function isPrime(n) {
    for (const p of primes) {
      if (p * p > n) break;
      if (n % p === 0) return false;
    }
    return n > 1;
  }
  const nodes = new Map(anchors.map(([q, descendants]) => [q, new Set(descendants)]));
  const children = new Map();
  const seen = new Set(), rounds = [];
  for (;;) {
    const old = [...nodes.keys()].sort((a, b) => a - b);
    const fresh = new Map();
    function products(start, product, descendants, direct) {
      for (let d = 2 * product; d <= bound + 1; d *= 2) {
        for (let t = d; t <= bound + 1; t *= 53) {
          const q = t - 1;
          if (q <= minimum || q === 53 || q % 3 !== 1 || seen.has(q)) continue;
          seen.add(q);
          if (!isPrime(q)) continue;
          fresh.set(q, new Set([...descendants, q]));
          children.set(q, direct);
        }
      }
      for (let j = start; j < old.length; j++) {
        const r = old[j];
        if (r > Math.floor((bound + 1) / (2 * product))) break;
        const subtree = nodes.get(r);
        if ([...subtree].some(s => descendants.has(s))) continue;
        products(j + 1, product * r, new Set([...descendants, ...subtree]), [...direct, r]);
      }
    }
    products(0, 1, new Set(), []);
    rounds.push(fresh.size);
    if (!fresh.size) break;
    for (const [q, tree] of fresh) nodes.set(q, tree);
  }
  return {nodes, children, rounds, tested: seen.size};
}

if (typeof module !== "undefined") module.exports = {buildCatalog};
