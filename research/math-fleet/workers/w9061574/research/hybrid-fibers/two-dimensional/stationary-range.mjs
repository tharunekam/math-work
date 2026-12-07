/** Bound all stationary horizontal covers for vertical periods in an inclusive range. */
import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";
import {coarseBound,possibleOrders} from "../../common-shear/exclude-stationary.mjs";

// Small-order enumeration is shared with the upstream worker's stationary argument.
const smallPrimeLimit = 2000000;

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function modularPower(base, exponent, p) {
  let answer = 1;
  while (exponent) {
    if (exponent % 2) answer = answer * base % p;
    base = base * base % p;
    exponent = Math.floor(exponent / 2);
  }
  return answer;
}

function smallOrders(limit) {
  // All products of residues below two million are exactly representable.
  const factor = new Int32Array(smallPrimeLimit + 1);
  for (let p = 2; p*p <= smallPrimeLimit; p++) {
    if (factor[p]) continue;
    for (let n = p*p; n <= smallPrimeLimit; n += p) if (!factor[n]) factor[n] = p;
  }
  const byPeriod = Array.from({length: limit + 1}, () => []);
  for (let p = 5; p <= smallPrimeLimit; p += 2) {
    if (factor[p]) continue;
    const primes = [];
    for (let n = p - 1; n > 1;) {
      const q = factor[n] || n;
      primes.push(q);
      while (n % q === 0) n /= q;
    }
    function order(base) {
      let n = p - 1;
      for (const q of primes) {
        while (n % q === 0 && modularPower(base, n / q, p) === 1) n /= q;
      }
      return n;
    }
    const vertical = order(3);
    if (vertical > limit) continue;
    const row = {p, e: order(2)};
    for (let d = vertical; d <= limit; d += vertical) byPeriod[d].push(row);
  }
  return byPeriod;
}

function maxFactorCount(value, smallBound) {
  let count = 0;
  const lower = BigInt(smallBound + 1);
  while (value >= lower) {
    value /= lower;
    count++;
  }
  return count;
}


function batchProfile(d, known, cutoff) {
  let residual=3n**BigInt(d)-1n;
  while (residual%2n===0n) residual/=2n;
  const orders=[];
  for (const {p,e} of known) {
    const q=BigInt(p);
    assert.equal(residual%q,0n);
    orders.push(e);
    while (residual%q===0n) residual/=q;
  }
  let residue=1n;
  const chunk=768;
  for (let first=1; first<=cutoff && residual>1n; first+=chunk) {
    const last=Math.min(first+chunk-1,cutoff);
    let v=residue, product=1n;
    for (let e=first; e<=last; e++) {
      v=2n*v%residual;
      product=product*(v-1n)%residual;
    }
    if (gcd(product,residual)===1n) { residue=v; continue; }
    for (let e=first; e<=last && residual>1n; e++) {
      residue=2n*residue%residual;
      const common=gcd(residue-1n,residual);
      if (common===1n) continue;
      for (let i=0; i<maxFactorCount(common,smallPrimeLimit); i++) orders.push(e);
      for (;;) {
        const div=gcd(common,residual);
        if (div===1n) break;
        residual/=div;
      }
      residue%=residual;
    }
  }
  return {orders:orders.sort((a,b)=>a-b), cutoff,
          unclassified:maxFactorCount(residual,smallPrimeLimit)};
}

function primeDivisors(n) {
  const fs=[];
  for (let p=2; p*p<=n; p++) {
    if (n%p) continue;
    fs.push(p);
    while (n%p===0) n/=p;
  }
  if (n>1) fs.push(n);
  return fs;
}

const largeOrders = [[26050081,4341680],[42521761,1063044],[47763361,597042]];
for (const [p,e] of largeOrders) {
  assert.deepEqual(primeDivisors(p),[p]);
  assert.equal(modularPower(2,e,p),1);
  for (const q of primeDivisors(e)) assert.notEqual(modularPower(2,e/q,p),1);
}

function boundRange(first,last) {
  if (!Number.isSafeInteger(first)||!Number.isSafeInteger(last)||first<1||last<first) {
    throw Error("Expected an inclusive range of positive integers");
  }
  const pools=smallOrders(last), stages=[0,0,0], remaining=[], fine=[];
  let maxN=0n,maxD=1n,worstD=0;
  for(let d=first;d<=last;d++){
    const N=3n**BigInt(d)-1n;
    let result,stage=0;
    for (const [cutoff,depths] of [[360,[0,3,5]],[8192,[5,6,7,8]],[1000000,[6,7,8]]]) {
      let known=pools[d];
      if (stage===2) {
        known=known.concat(largeOrders.filter(([p])=>N%BigInt(p)===0n).map(([p,e])=>({p,e})));
      }
      const profile=stage===0 ? possibleOrders(N,known,cutoff) : batchProfile(d,known,cutoff);
      for (const depth of depths) {
        result=coarseBound(profile,depth);
        if (result.numerator<result.denominator) break;
      }
      if (stage===2) {
        const f=gcd(result.numerator,result.denominator);
        fine.push([d,String(result.numerator/f)+"/"+String(result.denominator/f)]);
      }
      if (result.numerator<result.denominator) { stages[stage]++; break; }
      stage++;
    }
    if (result.numerator>=result.denominator) { remaining.push(d); continue; }
    if (result.numerator*maxD>maxN*result.denominator){
      maxN=result.numerator;maxD=result.denominator;worstD=d;
    }
  }
  const f=gcd(maxN,maxD);
  return {first,last,stages,remaining,fine,worstD,worst:String(maxN/f)+"/"+String(maxD/f)};
}

export {boundRange};
export function finalProfile(d) {
  const N=3n**BigInt(d)-1n;
  const known=smallOrders(d)[d].concat(largeOrders.filter(([p])=>N%BigInt(p)===0n).map(([p,e])=>({p,e})));
  return batchProfile(d,known,1_000_000);
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
const first=Number(process.argv[2]||720), last=Number(process.argv[3]||1679);
const receipt=boundRange(first,last);
if (first===720 && last===1679) {
  assert.deepEqual(receipt.stages,[914,42,4]);
  assert.deepEqual(receipt.remaining,[]);
  assert.deepEqual(receipt.fine.map(z=>z[0]),[720,1008,1200,1440]);
}
console.log(JSON.stringify(receipt,null,2));
}
