"use strict";

const {buildCatalog} = require("../child-sieve/ordinary-trees.js");

function check(ok, message) {
  if (!ok) throw new Error(message);
}
function modPower(a, k, n) {
  a = BigInt(a); k = BigInt(k); n = BigInt(n);
  let result = 1n;
  while (k) {
    if (k & 1n) result = result * a % n;
    a = a * a % n;
    k >>= 1n;
  }
  return result;
}
function factor(n) {
  const factors = [];
  for (let d = 2; d*d <= n; d += (d === 2 ? 1 : 2)) {
    if (n % d) continue;
    factors.push(d);
    while (n % d === 0) n /= d;
  }
  if (n > 1) factors.push(n);
  return factors;
}
function order2(q) {
  let k = q-1;
  for (const d of factor(k)) {
    while (k % d === 0 && modPower(2, k/d, q) === 1n) k /= d;
  }
  check(modPower(2,k,q) === 1n, "order certificate");
  return k;
}
function verify() {
  const B = 1000000000000;
  const catalog = buildCatalog(B, 1783, [[13,[13,7]],[127,[127]],[421,[421,211]]]);
  check(catalog.nodes.size === 987 && catalog.tested === 8810, "catalog");
  const roots = [...catalog.nodes.keys()].filter(q => q > 1783).sort((a,b) => a-b);

  // Each row gives a prime that would divide the binary component if v divided m.
  const forbidden = [[7,29],[9,37],[13,1613],[31,8681],[11,397],[37,149],
    [61,733],[17,137],[19,229],[383,4597],[109,5669],[13693,54773],
    [41,10169],[67,269]];
  for (const [v,h] of forbidden) {
    check(factor(h).length === 1 && factor(h)[0] === h, "witness primality");
    check(modPower(4,v,h) === BigInt(h-1), "binary witness");
    const forbiddenOrdinary = ![3,5,7,13,53,127,211,421].includes(h) &&
      (h % 3 === 2 || (h <= B && !catalog.nodes.has(h)));
    check(forbiddenOrdinary, "ordinary exclusion");
  }
  check(modPower(4,5,25) === 24n, "5 is simple");
  check(order2(53) === 52, "order modulo 53");
  const d5 = 12661582013;
  check(d5 % 8 === 5 && d5 % 13 !== 0, "Aurifeuillian obstruction");

  // A candidate with binary order divisible by 12 forces 13 to have supplier 2.
  function reaches13(q) { return catalog.nodes.get(q).has(13); }
  // The simultaneous occurrence of these three small primes would exceed 2.
  const clash = [3391,6781,8191];
  const clashNum = clash.reduce((s,q) => s*BigInt(q+1), 6946816n);
  const clashDen = clash.reduce((s,q) => s*BigInt(q), 3475355n);
  check(clashNum > 2n*clashDen, "small support collision");

  // Last binary origin: retain all finite candidates compatible with its donor slots.
  const last = 733722389293, edges = new Map([[13, new Map([[7,13]])],
    [127,new Map()], [421,new Map([[211,421]])]]);
  for (const q of roots) {
    const e = new Map();
    for (const child of catalog.children.get(q)) {
      e.set(child,q);
      for (const [a,b] of edges.get(child)) e.set(a,b);
    }
    edges.set(q,e);
  }
  const locks = edges.get(last);
  const compatible = roots.filter(q => [...edges.get(q)].every(([r,s]) =>
    !locks.has(r) || locks.get(r) === s));
  const scale = 10n**18n;
  const target = scale*(2n*3894n*6946816n-3894n**2n)/(2n*6946816n**2n);
  let upper = 0n;
  for (const q of compatible.map(BigInt)) {
    const den = 6n*q**3n;
    upper += (scale*(6n*q*q-3n*q+2n) + den-1n)/den;
  }
  const gap = target-upper;
  check(compatible.length === 88 && gap === 28269052012089n, "last binary origin");
  // The per-solution tail proved in ../locked-profile/README.md was independent
  // of 3|m; its input catalog is the full one before the supplier of 13 is locked.
  check(gap > 2100000000n + 1n, "tail and exceptional powers");

  const summaries = [];
  for (const r of [8191,524287]) {
    const ancestors = roots.filter(q => catalog.nodes.get(q).has(r));
    const suppliers = roots.filter(q => catalog.children.get(q).includes(r));
    check(ancestors.every(q => (q-1) % 524288 !== 0), "possible 53 root");
    check(ancestors.every(q => [2657,3761].every(p => (q-1)%p !== 0)),
          "possible prescribed residual root");
    const reasons = {};
    for (const q of ancestors) {
      const order = order2(q);
      let reason;
      if (order % 8 !== 4) reason = "wrong binary 2-adic order";
      else {
        const index = order/4;
        if (index%5 === 0 || forbidden.some(([v]) => index%v === 0))
          reason = "forbidden divisor of m";
        else if (index%3 === 0 && reaches13(q)) reason = "second supplier of 13";
        else if (clash.every(s => catalog.nodes.get(q).has(s))) reason = "abundance collision";
        else if (index%d5 === 0) reason = "divisor 5 modulo 8";
        else if (q === last) reason = "finite compatible abundance upper bound";
        else throw new Error("unresolved ancestor " + q);
      }
      reasons[reason] = (reasons[reason] || 0) + 1;
    }
    const least = suppliers[0];
    check(least === 2*r-1 && order2(least)%9 === 0, "least ordinary supplier");
    const second = roots.filter(q => catalog.children.get(q).includes(least));
    const lockedSecond = second.find(q => !reaches13(q));
    check(second[0] === (r === 8191 ? 3472771 : 436206367), "second supplier bound");
    check(lockedSecond === (r === 8191 ? 3472771 : 2147477503), "13-locked second supplier");
    summaries.push({minimumSecondIfLeast: second[0], minimumSecondIfLeastAnd3DividesM: lockedSecond, mersenne: r, directSuppliers: suppliers.length, ancestors: ancestors.length,
      leastSupplier: least, leastSupplierOrder: order2(least), reasons});
  }
  check(summaries[0].directSuppliers === 49 && summaries[1].directSuppliers === 24, "direct counts");
  check(summaries[0].ancestors === 276 && summaries[1].ancestors === 57, "ancestry counts");
  return {bound: B, summaries, lastOriginCompatibleRoots: compatible.length,
    lastOriginGapUnits: String(gap), unitsPerNaturalLog: String(scale)};
}
if (require.main === module) console.log(JSON.stringify(verify(),null,2));
