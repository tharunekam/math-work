#!/usr/bin/env node
// Verify prime-field rows of W91's immutable fifth-phase archive.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

const raw = readFileSync(process.argv[2]);
const digest = createHash("sha256").update(raw).digest("hex");
if (digest !== "b03260849bdf5d96adc93365f5652503e65673084cd99d9d6c10edf7dfe5aec1")
  throw Error("archive digest mismatch");
const low = Number(process.argv[3] ?? 7), high = Number(process.argv[4] ?? 65536);
if (!Number.isInteger(low) || !Number.isInteger(high) || low < 7 || low > high || high > 65536)
  throw Error("expected range within 7..65536");
const table = raw.toString("ascii").trim().split("\n").map(s => s.split(" ").map(Number));
const prime = new Uint8Array(high+1).fill(1);
prime.fill(0,0,2);
for (let d=2; d*d<=high; ++d) {
  if (prime[d]) for (let v=d*d; v<=high; v+=d) prime[v] = 0;
}
function divisors(n) {
  const found = [];
  for (let d=2; d*d<=n; d += d === 2 ? 1 : 2) {
    if (n % d) continue;
    found.push(d);
    while (n % d === 0) n /= d;
  }
  if (n > 1) found.push(n);
  return found;
}
let primeRows=0, sites=0, orders=0, checksum=0, maxPrime=0, expected=low;
for (const [q,p,k,h,t,n,u,v] of table) {
  if (k !== 1 || q < low || q > high) continue;
  while (expected<=high && !prime[expected]) ++expected;
  if (q !== expected++ || p !== q || h || !(u || v) ||
      [t,n,u,v].some(a => !Number.isInteger(a) || a < 0 || a >= q))
    throw Error("prime row or coordinate mismatch at "+q);
  const mod = (x) => { const r=x%q; return r<0 ? r+q : r; };
  // Each integer operation is exact: individual residues are below 2^16,
  // and the largest sum below is bounded by 3*2^32.
  function product(a,b) {
    const ef = a[1]*b[1]%q;
    return [mod(a[0]*b[0]-n*ef),mod(a[0]*b[1]+a[1]*b[0]+t*ef)];
  }
  const m = q*q-1;
  for (const e of [m,...divisors(m).map(d => m/d)]) {
    let x = [0,1], value=[1,0], j=e;
    while (j) {
      if (j % 2) value=product(value,x);
      x=product(x,x);
      j=Math.floor(j/2);
    }
    if ((value[0]===1 && value[1]===0) !== (e===m)) throw Error("order at "+q);
    ++orders;
  }
  let a=u,b=v;
  const L=2*q+3;
  for (let i=0; i<L; ++i) {
    if (a===1) throw Error("marked site at "+q+"/"+i);
    const c=mod(t*b-n*a);
    a=b; b=c;
  }
  sites+=L; ++primeRows; maxPrime=q;
  checksum=(checksum*257+a*3+b)%1000000007;
}
while (expected<=high && !prime[expected]) ++expected;
if (expected<=high) throw Error("missing prime row at "+expected);
console.log(JSON.stringify({archive_sha256:digest,low,high,prime_rows:primeRows,
  largest_prime:maxPrime,sites_checked:sites,exact_order_tests:orders,
  endpoint_rolling_checksum_mod_1000000007:checksum}));
