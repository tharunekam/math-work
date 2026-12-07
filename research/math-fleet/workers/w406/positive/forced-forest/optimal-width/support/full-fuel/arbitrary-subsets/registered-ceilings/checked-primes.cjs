"use strict";

// Every accepted number has either a trial-division proof or a Lucas
// certificate for a complete, recursively proved factorization of n-1.
// Failed Fermat tests only reject composites. Pollard rho proposes exact
// divisors; all proposals are checked before use.
function makePrimeOracle() {
  const small = [];
  for (let n = 2; n <= 251; n++) if (!small.some(p => n%p === 0)) small.push(n);
  const cache = new Map();
  const factorCache = new Map();
  let trialFallbacks = 0, lucas = 0, rejected = 0;
  function gcd(a,b) {
    while (b) [a,b] = [b,a%b];
    return a;
  }
  function pow(base, exponent, n) {
    let value=1n;
    while(exponent) {
      if (exponent&1n) value=value*base%n;
      exponent>>=1n;
      if (exponent) base=base*base%n;
    }
    return value;
  }
  function trial(n) {
    for (let q=3;q*q<=n;q+=2) if(n%q===0) return q;
    return n;
  }
  function divisor(n) {
    const m=BigInt(n);
    for (let c=1n;c<=16n;c++) {
      const step=x=>(x*x+c)%m;
      let a=2n,b=2n,d=1n;
      for(let i=0;d===1n && i<80000;i++) {
        a=step(a); b=step(step(b));
        d=gcd(a>b?a-b:b-a,m);
      }
      if(d>1n&&d<m) return Number(d);
    }
    return trial(n);
  }
  function factors(n) {
    if(factorCache.has(n)) return factorCache.get(n);
    const original=n;
    const parts=[];
    for(const q of small) while(n%q===0) {parts.push(q);n/=q;}
    if(n>1) {
      if(prime(n)) parts.push(n);
      else {
        const d=divisor(n);
        if(!(1<d&&d<n&&n%d===0)) throw Error("Invalid divisibility witness for "+n);
        parts.push(...factors(d),...factors(n/d));
      }
    }
    parts.sort((a,b)=>a-b);
    if(parts.reduce((a,p)=>a*BigInt(p),1n)!==BigInt(original)) throw Error("Incomplete factorization");
    factorCache.set(original,parts);
    return parts;
  }
  function prime(n) {
    if(!Number.isSafeInteger(n)||n<2) return false;
    if(cache.has(n)) return cache.get(n);
    for(const q of small) {
      if(q*q>n) return true;
      if(n%q===0) return false;
    }
    const m=BigInt(n), order=m-1n;
    if(pow(2n,order,m)!==1n) {rejected++;return false;}
    const ps=[...new Set(factors(n-1))].map(BigInt);
    for(let a=2n;a<=129n&&a<m;a++) {
      if(pow(a,order,m)!==1n) {rejected++;cache.set(n,false);return false;}
      if(ps.every(q=>gcd((pow(a,order/q,m)+m-1n)%m,m)===1n)) {
        lucas++;cache.set(n,true);return true;
      }
    }
    trialFallbacks++;
    const result=trial(n)===n;
    cache.set(n,result);
    return result;
  }
  return {prime, factors, pow, gcd, statistics:()=>({lucas,rejected,trialFallbacks,completeFactorizations:factorCache.size})};
}
module.exports = {makePrimeOracle};