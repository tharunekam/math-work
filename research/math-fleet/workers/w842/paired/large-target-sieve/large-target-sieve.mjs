import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

function primesBelow(n) {
  const prime = new Uint8Array(n).fill(1);
  prime[0] = prime[1] = 0;
  for (let p = 2; p*p < n; p++) {
    if (!prime[p]) continue;
    for (let k = p*p; k < n; k += p) prime[k] = 0;
  }
  return Array.from(prime, (_,i) => i).filter(i => prime[i]);
}

function wheel(primes) {
  const period = primes.reduce((n,p) => n*p,1);
  const bits = new Uint8Array(period).fill(1);
  for (const p of primes) {
    for (let k = 0; k < period; k += p) bits[k] = 0;
  }
  const prefix = new Int32Array(2*period+1);
  for (let i = 0; i < 2*period; i++) prefix[i+1] = prefix[i]+bits[i%period];
  const phi = prefix[period];
  const cache = new Map();
  function range(length) {
    if (cache.has(length)) return cache.get(length);
    const blocks = Math.floor(length/period);
    const rest = length%period;
    let lo = rest;
    let hi = 0;
    for (let i = 0; i < period; i++) {
      const count = prefix[i+rest]-prefix[i];
      lo = Math.min(lo,count);
      hi = Math.max(hi,count);
    }
    const result = [lo+blocks*phi,hi+blocks*phi];
    cache.set(length,result);
    return result;
  }
  return {period,phi,range};
}

function finiteSieve(primes, oracle, limit, width) {
  const medium = primes.filter(p => 17 < p && p < limit);
  const [minimum, maximum] = oracle.range(width);
  const possibleBad = medium.reduce((total,p) =>
    total + oracle.range(Math.ceil(width/p))[1],0);
  assert.ok(minimum > possibleBad);
  return {limit,width,mediumPrimes:medium.length,minimum,maximum,possibleBad,
    guaranteed:minimum-possibleBad};
}

export function verifyLargeTarget() {
  const primes = primesBelow(3001);
  const small = primes.filter(p => p <= 17);
  const medium = primes.filter(p => p > 17);
  const oracle = wheel(small);
  assert.equal(oracle.period,510510);
  assert.equal(oracle.phi,92160);
  assert.ok(6*oracle.phi > oracle.period);
  assert.equal(medium.length,423);
  const scale = 1000000000n;
  const reciprocalNumerator = medium.reduce((s,p) =>
    s + (scale+BigInt(p)-1n)/BigInt(p),0n);
  assert.ok(20n*reciprocalNumerator < 19n*scale);
  assert.ok(2n**23n > 120n*424n*128n);
  // If m>=2^96 then m^7>=2^672>2^(60*11).
  assert.ok(96*7 >= 60*11);

  const candidates = primes.filter(p => p > 1500).slice(0,11);
  assert.equal(candidates.at(-1),1583);
  const product = candidates.reduce((v,p) => v*BigInt(p),1n);
  assert.ok(product > 1500n*2n**96n);
  const first = finiteSieve(primes,oracle,1600,49152);
  const firstCost = 26n*1583n**2n*49152n;
  assert.ok(firstCost <= 2n**42n);

  const short = candidates.slice(0,5);
  assert.equal(short.at(-1),1549);
  const shortProduct = short.reduce((v,p) => v*BigInt(p),1n);
  assert.ok(shortProduct > 1500n*2n**42n);
  const second = finiteSieve(primes,oracle,1549,45056);
  const cutoff = 20n*1549n**2n*45056n;
  assert.ok(cutoff < 2n**41n);
  // e>8/3 and hence e^8>(3/2)*1501.
  assert.ok(2n*8n**8n > 3n*1501n*3n**8n);
  return {role:"finite arithmetic checks for the large-target argument",
    wheelPeriod:oracle.period,wheelPhi:oracle.phi,middlePrimes:medium.length,
    reciprocalUpperNumerator:reciprocalNumerator.toString(),scale:scale.toString(),
    candidates,candidateProduct:product.toString(),first,firstCost:firstCost.toString(),
    short,shortProduct:shortProduct.toString(),second,cutoff:cutoff.toString()};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyLargeTarget(),null,2));
}
