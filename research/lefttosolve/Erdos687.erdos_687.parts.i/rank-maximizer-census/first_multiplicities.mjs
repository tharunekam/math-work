import { readFileSync } from "node:fs";

function read(name) {
  return JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
}

function verifyFirstCounts(physical, original, extra) {
  function gcd(a,b) {
    while (b) [a,b] = [b, a % b];
    return a < 0n ? -a : a;
  }
  function pow(a, k, n) {
    let v = 1n;
    while (k) {
      if (k % 2n) v = v * a % n;
      a = a * a % n;
      k /= 2n;
    }
    return v;
  }
  const certificates = {...original.primality, ...extra.primality};
  const verified = new Set();
  function prime(n) {
    if (verified.has(String(n))) return true;
    if (n < 2n) return false;
    if (n <= 100000n) {
      for (let i = 2n; i*i <= n; i++) if (n % i === 0n) return false;
    } else {
      const factors = certificates[String(n)];
      if (!factors || new Set(factors.map(t=>t[0])).size !== factors.length) return false;
      let F = 1n;
      for (const [s,e,base] of factors) {
        const q=BigInt(s), a=BigInt(base);
        if (q >= n || !prime(q) || !Number.isSafeInteger(e) || e<1) return false;
        F *= q**BigInt(e);
        if (pow(a,n-1n,n) !== 1n || gcd(pow(a,(n-1n)/q,n)-1n,n) !== 1n) return false;
      }
      if ((n-1n)%F || F*F <= n) return false;
    }
    verified.add(String(n));
    return true;
  }
  const counts = {};
  for (const [rk,data] of Object.entries(physical)) {
    const start = BigInt(data.firstStart);
    const active = data.cylinders.filter(c=>c.fixed.every(([p,r])=>start%BigInt(p)===BigInt(r)));
    if (active.length !== 1) throw Error(`ambiguous first cylinder at rank ${rk}`);
    const c=active[0], table=extra.factorizations[rk] || {};
    if (Object.keys(table).length !== c.holes.length) throw Error("wrong number of hole factorizations");
    const small = c.fixed.map(t=>BigInt(t[0]));
    if (small.some(p=>!prime(p))) throw Error("composite fixed modulus factor");
    let radicals=[small.reduce((a,b)=>a*b,1n)];
    for (const h of c.holes) {
      const factors=table[h].map(BigInt);
      if (factors.some(p=>!prime(p)) || factors.reduce((a,b)=>a*b,1n) !== start+BigInt(h)) throw Error(`invalid hole ${rk}/${h}`);
      const choices=[...new Set(factors)];
      if (radicals.some(m=>choices.some(p=>m%p===0n))) throw Error("reused modulus prime");
      radicals=radicals.flatMap(m=>choices.map(p=>m*p));
    }
    if (new Set(radicals).size !== radicals.length) throw Error("duplicated radical");
    if (!radicals.includes(BigInt(original.examples[rk].radical))) throw Error("original witness missing");
    for (const m of radicals) {
      for (let j=0;j<=data.gap;j++) {
        const unit=gcd(m,start+BigInt(j))===1n;
        if (unit !== (j===0 || j===data.gap)) throw Error(`bad actual gap ${rk}/${j}`);
      }
    }
    counts[rk]=radicals.length;
    if (counts[rk] !== extra.counts[rk]) throw Error(`count mismatch ${rk}`);
  }
  return {counts, total:Object.values(counts).reduce((a,b)=>a+b,0), provenPrimes:verified.size};
}

const result = verifyFirstCounts(read("physical-starts.json"), read("first-witnesses.json"), read("first-multiplicities.json"));
if (result.total !== 98) throw Error("incorrect total");
console.log(JSON.stringify(result));
