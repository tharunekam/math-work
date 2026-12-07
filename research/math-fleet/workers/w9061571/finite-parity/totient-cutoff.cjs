"use strict";
const assert = require("node:assert/strict");

const limit = 1_000_000;
const firstPrimes = [2, 3, 5, 7, 11, 13];

function phiAndFactors(n) {
  let x = n, phi = n;
  const factors = [];
  for (let p = 2; p * p <= x; p++) {
    if (x % p !== 0) continue;
    factors.push(p);
    phi = phi / p * (p - 1);
    while (x % p === 0) x /= p;
  }
  if (x > 1) {
    factors.push(x);
    phi = phi / x * (x - 1);
  }
  return {y:n, phi, product:n * phi, factors};
}

function run() {
  const intermediateBounds = [12_599, 2_193, 2_091];
  assert(12_600n ** 3n > 2n * BigInt(limit) ** 2n);
  assert(firstPrimes.reduce((a,b)=>a*b,1) > intermediateBounds[0]);
  assert(16 * 2194 ** 2 > 77 * limit);
  assert(firstPrimes.slice(0,5).reduce((a,b)=>a*b,1) > intermediateBounds[1]);
  assert(8 * 2092 ** 2 > 35 * limit);
  assert(20 * 1981 ** 2 > 77 * limit);
  const largest = phiAndFactors(1980);
  const remaining = [2010, 2040, 2070].map(phiAndFactors);
  assert(largest.product <= limit && remaining.every(x => x.product > limit));
  const multiples = [];
  for (let y = 1981; y <= intermediateBounds[2]; y++)
    if (y % 30 === 0) multiples.push(y);
  assert.deepEqual(multiples,remaining.map(x=>x.y));

  // Independent sieve covers even y up to the literal upper limit y <= y*phi(y).
  const phis = Uint32Array.from({length:limit+1},(_,i)=>i);
  for (let p=2;p<=limit;p++) if(phis[p]===p)
    for (let y=p;y<=limit;y+=p) phis[y]-=phis[y]/p;
  let count=0, max=0;
  for (let y=1;y<=limit;y++) if(y*phis[y]<=limit) {count++;max=y;}
  assert.equal(count,1358);
  assert.equal(max,largest.y);
  return {limit,intermediateBounds,remaining,largest,sieve:{through:limit,count,max}};
}
if(require.main===module) process.stdout.write(JSON.stringify(run(),null,2)+"\n");
module.exports=run;
