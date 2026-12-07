import { readFileSync } from 'node:fs';

function verticalAudit(table, fifth) {
  function gcd(a, b) {
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function mod(a, n) { return ((a % n) + n) % n; }
  function inverse(a, n) {
    let b = n, u = 1, v = 0;
    while (b) {
      const q = Math.floor(a / b);
      [a, b] = [b, a % b];
      [u, v] = [v, u - q * v];
    }
    invariant(a === 1, "noninvertible residue");
    return mod(u, n);
  }
  function invariant(b, detail) { if (!b) throw new Error(detail); }
  function powmod(a, n, m) {
    let r = 1n;
    while (n) {
      if (n % 2n) r = r * a % m;
      a = a * a % m;
      n /= 2n;
    }
    return r;
  }
  // Certify that all integer residue classes are covered, without
  // allocating the full 236107872000-cell common period.
  let nodes = 0;
  function covers(rows) {
    nodes++;
    if (rows.some(([a, n]) => n === 1)) return true;
    if (!rows.length) return false;
    const qs = [2, 3, 5, 7, 11, 13, 17, 19];
    const weights = qs.map(q => rows.reduce((s, [a, n]) =>
      s + (n % q === 0 ? 1 / n : 0), 0));
    const w = Math.max(...weights);
    invariant(w > 0, "missing prime divisor for branching");
    const q = qs[weights.indexOf(w)];
    for (let r = 0; r < q; r++) {
      const child = [];
      for (const [a, n] of rows) {
        if (n % q === 0) {
          if (a % q === r) child.push([(a - r) / q, n / q]);
        } else {
          child.push([mod((a - r) * inverse(q, n), n), n]);
        }
      }
      if (!covers(child)) return false;
    }
    return true;
  }
  const cache = new Map();
  function cyclotomicAtTwo(n) {
    if (cache.has(n)) return cache.get(n);
    let x = 2n ** BigInt(n) - 1n;
    for (let d = 1; d < n; d++) {
      if (n % d === 0) x /= cyclotomicAtTwo(d);
    }
    cache.set(n, x);
    return x;
  }
  function strip(n, forbidden) {
    let g;
    while ((g = gcd(n, forbidden)) > 1n) n /= g;
    return n;
  }
  function prime(n) {
    if (n < 2) return false;
    for (let p = 2; p * p <= n; p++) if (n % p === 0) return false;
    return true;
  }
  function perfectPower(n) {
    const bits = n.toString(2).length;
    // Testing prime exponents suffices. Binary search with exact integers.
    for (let k = 2; k < bits; k++) {
      if (!prime(k)) continue;
      let lo = 2n, hi = 2n ** BigInt(Math.ceil(bits / k));
      while (lo <= hi) {
        const a = (lo + hi) / 2n, b = a ** BigInt(k);
        if (b === n) return true;
        if (b < n) lo = a + 1n;
        else hi = a - 1n;
      }
    }
    return false;
  }
  const M = BigInt(fifth.modulus), seed = BigInt(fifth.seed);
  const m = powmod(seed, 7n, M);
  const blocked = new Map([[4,[5]], [48,[97,673]], [144,[577]],
    [336,[2017]], [1170,[1171]], [1404,[9829]]]);
  const shared = new Map([[4,[0,5]], [48,[10,673]], [1170,[85,1171]]]);
  const repairs = new Map([[144,[42,[[0,2],[1,4],[3,4]]]],
    [336,[62,[[0,3],[1,3],[2,9],[5,9],[8,9]]]],
    [1404,[419,[[0,3],[1,3],[2,6],[5,6]]]]]);
  const rows = [], original = [], needs = new Map();
  for (const [e, residues, publishedCapacity] of table) {
    const known = blocked.get(e) ?? [];
    invariant(known.every(prime), "old intersection: nonprime");
    const support = strip(cyclotomicAtTwo(e), BigInt(e));
    const intersection = gcd(support, M);
    invariant(known.reduce((v,p)=>v*BigInt(p),1n) === intersection, "old intersection at "+e);
    invariant(new Set(residues).size === residues.length &&
      residues.every(a => Number.isInteger(a) && a >= 0 && a < e), "invalid table row");
    for (const a of residues) original.push([a,e]);
    const reused = shared.get(e);
    if (reused) {
      const [a,p] = reused, P = BigInt(p);
      invariant(known.includes(p) && residues.includes(a), "invalid shared prime");
      invariant((m * powmod(3n,56n,P) * powmod(2n,BigInt(a+1139),P)+1n)%P === 0n,
        "old/new incompatibility at "+p);
    }
    const repair = repairs.get(e);
    invariant(!repair || residues.includes(repair[0]), "missing repair");
    for (const a of residues) {
      if (repair && a === repair[0]) {
        const split = repair[1];
        invariant(covers(split), "subdivision does not cover");
        for (const [b,q] of split) {
          rows.push([a+e*b,e*q]);
          needs.set(e*q, (needs.get(e*q) ?? 0) + 1);
        }
      } else rows.push([a,e]);
    }
    const retained = residues.length - (repair ? 1 : 0) - (reused ? 1 : 0);
    // Table 3 gives a published lower bound, including any blocked primes.
    // The repaired e=48 uses the shared prime for every retained row,
    // so avoiding two old primes does not demand negative spare capacity.
    invariant(retained <= Math.max(0, publishedCapacity-known.length),
      "shortage of advertised primitive primes at "+e);
  }
  invariant(covers(original), "original table does not cover");
  invariant(covers(rows), "repaired table does not cover");
  const fresh = [];
  for (const [e, added] of [...needs].sort((a,b)=>a[0]-b[0])) {
    const baseline = table.find(r=>r[0]===e)?.[1].length ?? 0;
    let x = strip(cyclotomicAtTwo(e), M*BigInt(e));
    const small = [];
    for (let p=e+1; p<=10000000 && x>1n; p+=e) {
      const P = BigInt(p);
      if (x%P) continue;
      invariant(prime(p), "unexpected composite trial factor");
      small.push(p);
      while (x%P===0n) x/=P;
    }
    let residualCapacity = Number(x>1n);
    if (x>1n && powmod(3n,x-1n,x)!==1n && !perfectPower(x)) residualCapacity=2;
    const lowerBound = small.length + residualCapacity;
    invariant(lowerBound >= baseline + added, "insufficient new primitive primes at "+e);
    fresh.push({order:e, baseline, added, small, residualDigits:x.toString().length,
      residualCapacity, lowerBound});
  }
  return {oldRows:original.length, repairedRows:rows.length, exactCoverNodes:nodes,
    commonL:56, exponentTranslation:1139, shared:[...shared.values()].map(x=>x[1]),
    fresh, rootSolved:false, seventhPowerForCombinedMultiplier:"unproved"};
}

const read = path => JSON.parse(readFileSync(new URL(path, import.meta.url), 'utf8'));
console.log(JSON.stringify(verticalAudit(read('./s-table.json'), read('../fifth-cover/c4-verified.json')), null, 2));
