// Independent exhaustive trial-division replay. All products above 2^53 use BigInt.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

const stop = 100_000_000_000;
const period = 161280;
const maximum = Math.floor(Math.sqrt(2 * stop + 3));
const composite = new Uint8Array(maximum + 1);
const primes = [];
for (let n = 2; n <= maximum; n++) {
  if (composite[n]) continue;
  primes.push(n);
  for (let t = n*n; t <= maximum; t += n) composite[t] = 1;
}

function isPrime(n) {
  for (const p of primes) {
    if (p*p > n) break;
    if (n%p === 0) return n === p;
  }
  return n >= 2;
}

const required = new Set();
const smallPrimes = primes.filter(p => p <= 997);
for (let q = period - 1; q < stop; q += period) {
  const a = 2*q + 1, b = 2*q + 3;
  if (smallPrimes.some(p => q%p === 0 || a%p === 0 || b%p === 0)) continue;
  if ([q, a, b].every(n => isPrime(n))) required.add(q + ":1");
}

const square = BigInt(stop)**2n;
for (const q of primes) {
  if (q*q >= stop) break;
  if (q%30 !== 29) continue;
  const base = BigInt(q);
  for (let k = 3, s = base**3n; base*s < square; k += 2, s *= base*base)
    if (s % BigInt(period) === BigInt(period-1)) required.add(q + ":" + k);
}

function powerMod(base, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent & 1n) result = result * base % modulus;
    base = base * base % modulus;
    exponent >>= 1n;
  }
  return result;
}

const raw = readFileSync(new URL("./hundred-billion-factors.tsv", import.meta.url));
const hash = createHash("sha256").update(raw).digest("hex");
if (hash !== "2d14ca2d4b23ab04b8cce11eb37b5aacbdef3dfc1296999453c799dfd2c31d44")
  throw Error("Unexpected certificate");
const [header, ...rows] = raw.toString().trimEnd().split("\n");
if (header !== "q\tk\tform\tdivisor") throw Error("Unexpected table schema");
let maximumFactor = 0;
const levels = new Map();
for (const row of rows) {
  const [q, k, form, divisor] = row.split("\t").map(Number);
  if (!required.delete(q + ":" + k) || divisor <= 1) throw Error(row);
  const p = BigInt(divisor), s = BigInt(q)**BigInt(k);
  if (form === -1 || form === -3) {
    const exponent = 2n*s - BigInt(form);
    if (exponent <= p || exponent%p !== 0n) throw Error(row);
  } else {
    if (form < 1 || form > 30 || BigInt(divisor.toString(2).length) >= 2n*s) throw Error(row);
    const x = powerMod(4n,s,p);
    const value = form === 1 ? 2n*x-1n
                : form === 2 ? 4n*x-3n
                : 1n + (1n << BigInt(form-2))*(4n*x-1n);
    if (value%p !== 0n) throw Error(row);
  }
  maximumFactor = Math.max(maximumFactor,divisor);
  levels.set(k,(levels.get(k) ?? 0)+1);
}
if (required.size || rows.length !== 3117 || levels.get(1)!==3111 || levels.get(3)!==6)
  throw Error("Coverage failed");
console.log(JSON.stringify({rows:rows.length, levels:Object.fromEntries(levels),
                             maximumFactor, sha256:hash}));
