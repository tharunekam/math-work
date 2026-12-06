'use strict';

// Exact reverse enumeration of isolated critical parents at x=3/4.
// The inputs are Q >= 64, a positive odd maximum reduced defect, and optional
// requested k's. The normalized odds for each hit are Q²V(Q²)/(phi(m)(p-1)).
function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}

function makePrimes(limit) {
  const composite = new Uint8Array(limit + 1);
  const primes = [];
  for (let p = 2; p <= limit; ++p) {
    if (composite[p]) continue;
    primes.push(p);
    if (p * p <= limit) {
      for (let n = p * p; n <= limit; n += p) composite[n] = 1;
    }
  }
  return primes;
}

function largestPrime(n, smallPrimes) {
  let last = 1;
  for (const p of smallPrimes) {
    if (p * p > n) break;
    if (n % p === 0) {
      last = p;
      do n /= p; while (n % p === 0);
    }
  }
  return Math.max(n, last);
}

// Inputs have gcd(c,d)=1. Success returns the exact ordered descending support.
function invertEuler(c, d, firstBound, smallPrimes) {
  if (c > d || (c < d && (d % 2 === 0 || d % 3 === 0))) return null;
  const support = [];
  let upper = firstBound;
  while (c !== d) {
    const q = largestPrime(d, smallPrimes);
    if (q <= 3 || q >= upper) return null;
    const common = gcd(c, q - 1);
    c /= common;
    d = (d / q) * ((q - 1) / common);
    if (c > d || d % 2 === 0 || d % 3 === 0) return null;
    support.push(q);
    upper = q;
  }
  return c === 1 ? support : null;
}

function ceilDiv3(a) {
  return Math.floor((a + 2) / 3);
}

function floorRatio(a, b) {
  return a >= 0n ? a / b : -((-a + b - 1n) / b);
}

function enumerate(Q, ks) {
  if (!Number.isSafeInteger(Q) || Q < 64 || ks.length === 0 ||
      ks.some(k => !Number.isSafeInteger(k) || k < 1 || k % 2 !== 1) ||
      new Set(ks).size !== ks.length) throw Error('invalid Q or defects');
  const hi = Math.floor(5 * Q / 4);
  const maxK = Math.max(...ks);
  if (!Number.isSafeInteger((hi + 10) * maxK) || !Number.isSafeInteger(5 * Q))
    throw Error('intermediate product exceeds safe integers');
  const maxD = Math.max(hi, ceilDiv3((hi + 9) * maxK));
  const small = makePrimes(Math.ceil(Math.sqrt(maxD)) + 1);
  // Rank bound 4^(2^r) >= 1+3Q/4. Use integer arithmetic with a doubling exponent.
  let rank = 0, bound = 4n;
  while (4n * (bound - 1n) < 3n * BigInt(Q)) {
    ++rank;
    bound *= bound;
  }
  const modulus = 4 * 2 ** rank;
  const H = BigInt(Q) ** 2n, hits = [];
  let primeCount = 0, inversions = 0;
  const segmentSize = 1 << 18;
  for (let low = Q; low <= hi; low += segmentSize) {
    const high = Math.min(low + segmentSize - 1, hi);
    const composite = new Uint8Array(high - low + 1);
    for (const p of small) {
      if (p * p > high) break;
      for (let m = Math.max(p * p, Math.ceil(low / p) * p); m <= high; m += p)
        composite[m - low] = 1;
    }
    for (let p = low; p <= high; ++p) {
      if (composite[p - low]) continue;
      ++primeCount;
      for (const k of ks) {
        // |Delta| <= 10k, and Delta = p*k (mod 4*2^rank).
        const pk = p * k;
        const first = -10 * k + (pk + 10 * k) % modulus;
        for (let delta = first; delta <= 10 * k; delta += modulus) {
          const numD = (p - 1) * k - delta;
          if (numD % 3 !== 0) continue;
          const d = numD / 3, c = (pk - delta) / 4;
          if (d <= 0 || c <= 0 || gcd(c, d) !== 1 || d % 2 === 0 || d % 3 === 0) continue;
          const j = Number(floorRatio(H * BigInt(delta), 4n * BigInt(d) * BigInt(p)));
          if (j < -4 || j > 3) continue;
          ++inversions;
          const factors = invertEuler(c, d, Q, small);
          if (factors === null) continue;
          let m = 1n, phi = 1n;
          for (const q of factors) {
            m *= BigInt(q);
            phi *= BigInt(q - 1);
          }
          // Check the actual quotient, reduced defect and signed floor independently.
          const g = m / BigInt(d);
          if (m !== g * BigInt(d) || phi !== g * BigInt(c) ||
              4n * phi - 3n * m !== g * BigInt(k) ||
              floorRatio(H * (4n * phi * BigInt(p-1) - 3n * m * BigInt(p)),
                         4n * m * BigInt(p)) !== BigInt(j))
            throw Error('inverse reconstruction disagrees with signed ratio');
          hits.push({p, k, delta, j, factors, m:String(m), phi:String(phi),
                     g:String(g), oddsDen:String(phi * BigInt(p - 1))});
        }
      }
    }
  }
  return {Q, ks, primeCount, rankLowerBound:rank, inversions, hits};
}

function gcdBig(a,b) {
  while(b!==0n) [a,b]=[b,a%b];
  return a;
}

// Exact integer floor of Q^(a/b), using the floating estimate only as a start.
function rootFloor(Q,a,b) {
  const target=BigInt(Q)**BigInt(a);
  let v=BigInt(Math.floor(Q**(a/b)));
  while((v+1n)**BigInt(b)<=target) ++v;
  while(v**BigInt(b)>target) --v;
  return Number(v);
}

function summarize(row) {
  const cuts=[
    ['H^1/4',rootFloor(row.Q,1,2)],
    ['H^17/64',rootFloor(row.Q,17,32)],
    ['H^9/32',rootFloor(row.Q,9,16)],
    ['Q-1',row.Q-1],
  ];
  const byCut=cuts.map(([cut,B])=>{
    const odds=Array.from({length:8},()=>[0n,1n]);
    const count=Array(8).fill(0);
    for(const hit of row.hits) {
      if((hit.factors[0]||1)>B) continue;
      const index=hit.j+4, [a,b]=odds[index], d=BigInt(hit.oddsDen);
      const numerator=a*d+b, denominator=b*d, h=gcdBig(numerator,denominator);
      odds[index]=[numerator/h,denominator/h];
      ++count[index];
    }
    return {cut,B,count,odds:odds.map(([a,b])=>String(a)+'/'+String(b))};
  });
  return {...row,H:String(BigInt(row.Q)**2n),byCut};
}

const panels=[
  ...[64,100,250,256,625,1200,2401,4096,10000,16384,60000,65536,100000,262144,1000000,2097152]
    .map(Q=>[Q,31]),[4000000,15],[8388608,9],[16777216,3],[33554432,3],[80000000,3],
];

if(require.main===module) {
  const rows=panels.map(([Q,K])=>summarize(enumerate(Q,Array.from({length:(K+1)/2},(_,i)=>2*i+1))));
  console.log(JSON.stringify({schema:1,rows},null,2));
}
module.exports={enumerate,invertEuler,makePrimes,summarize};
