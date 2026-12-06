'use strict';

// Each prime L in [lo, hi] is produced exactly once by an ordinary segmented sieve.
// All sieve indices and their arithmetic are exact Numbers within these bounds.
function primeTable(limit) {
  const composite=new Uint8Array(limit+1), primes=[];
  for(let i=2;i<=limit;++i) {
    if(composite[i]) continue;
    primes.push(i);
    if(i*i<=limit) for(let j=i*i;j<=limit;j+=i) composite[j]=1;
  }
  return primes;
}
function primesBetween(lo,hi,basis) {
  const composite=new Uint8Array(hi-lo+1);
  for(const p of basis) {
    if(p*p>hi) break;
    for(let j=Math.max(p*p,Math.ceil(lo/p)*p);j<=hi;j+=p) composite[j-lo]=1;
  }
  const primes=[];
  for(let j=Math.max(2,lo);j<=hi;++j) if(!composite[j-lo]) primes.push(j);
  return primes;
}
function gcd(a,b) {
  while(b!==0n) [a,b]=[b,a%b];
  return a;
}
function modularPower(a,e,n,counter) {
  a%=n;
  let r=1n;
  while(e>0n) {
    if(e&1n) {r=r*a%n; ++counter.multiplies;}
    e>>=1n;
    if(e) {a=a*a%n; ++counter.squares;}
  }
  return r;
}
const u=6n, E=u**4n, base=3n**E;
function checkRange(lo,hi,direct=false) {
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<33333333334||lo>hi||
     hi>2**45) throw Error('outside verified index range');
  const basis=primeTable(Math.floor(Math.sqrt(hi))+1), start=Date.now();
  const stats={lo,hi,primes:0,dOne:0,dObstruction:0,dExceptional:0,reducedPass:0,
    directPrimePass:0,confirmedComposite:[],uncertified:[],squares:0,multiplies:0,
    directOps:{squares:0,multiplies:0}};
  for(let first=lo; first<=hi; first+=250000) {
    for(const entry of primesBetween(first,Math.min(first+249999,hi),basis)) {
      ++stats.primes;
      const L=BigInt(entry), k=u*L, exponent=k**4n, N=exponent+1n;
      const d=gcd(N,(base-1n)%N);
      let pass=false;
      if(d===1n) {
        ++stats.dOne;
        pass=modularPower(base,L,N,stats)===1n;
        if(pass) ++stats.reducedPass;
      } else if(d%L!==1n) {
        ++stats.dObstruction;
      } else {
        ++stats.dExceptional;
        pass=modularPower(3n,exponent,N,stats)===1n;
      }
      if(!direct && !pass) continue;
      const full=modularPower(3n,exponent,N,stats.directOps)===1n;
      if(pass && !full) throw Error('reduced/full mismatch');
      if(!full) continue;
      // A proper known divisor certifies compositeness. For other full hits,
      // certify primality via the completely factored N-1; retain any unresolved case.
      if(d>1n && d<N) {
        if(!pass) throw Error('missed composite');
        stats.confirmedComposite.push([entry,d.toString()]);
        continue;
      }
      const residual=[2n,3n,L].filter((q,i,arr)=>arr.indexOf(q)===i);
      let prime=true;
      for(const q of residual) {
        let found=false;
        for(let b=2n;b<=100n;++b) {
          if(modularPower(b,exponent,N,stats.directOps)!==1n) break;
          if(gcd(modularPower(b,exponent/q,N,stats.directOps)-1n,N)===1n) {
            found=true; break;
          }
        }
        if(!found) {prime=false;break;}
      }
      if(prime) ++stats.directPrimePass;
      else stats.uncertified.push([entry,pass]);
    }
  }
  stats.elapsedMs=Date.now()-start;
  return stats;
}
function bench(lo,hi) {
  const basis=primeTable(Math.floor(Math.sqrt(hi))+1);
  const primes=primesBetween(lo,hi,basis);
  const rows=primes.map(j=>{
    const L=BigInt(j),k=6n*L,e=k**4n;
    return [L,e,e+1n];
  });
  const result=[];
  for(const type of ['original','sieve','sieve','original']) {
    const c={type,squares:0,multiplies:0,passed:0,elapsedMs:0};
    const start=Date.now();
    for(const [L,e,N] of rows) {
      let pass=false;
      if(type==='original') pass=modularPower(3n,e,N,c)===1n;
      else {
        const d=gcd(N,(base-1n)%N);
        if(d===1n) pass=modularPower(base,L,N,c)===1n;
        else if(d%L===1n) pass=modularPower(3n,e,N,c)===1n;
      }
      if(pass) ++c.passed;
    }
    c.elapsedMs=Date.now()-start;
    result.push(c);
  }
  return {lo,hi,primes:rows.length,result};
}
function independentCalibration(lo,hi) {
  function primeSmall(n) {
    if(n<2 || n%2===0) return n===2;
    for(let d=3;d*d<=n;d+=2) if(n%d===0) return false;
    return true;
  }
  function powerLR(a,e,n) {
    let r=1n;
    for(const b of e.toString(2)) {
      r=r*r%n;
      if(b==='1') r=r*a%n;
    }
    return r;
  }
  let primes=0,passes=0;
  const raw=[];
  for(let L=lo;L<=hi;L++) {
    if(!primeSmall(L)) continue;
    ++primes;
    const l=BigInt(L),e=(6n*l)**4n,n=e+1n;
    if(powerLR(3n,e,n)!==1n) continue;
    ++passes;
    const proofs=[];
    for(const q of [2n,3n,l]) {
      let good=false;
      for(let a=2n;a<100n;++a) {
        if(powerLR(a,e,n)===1n && gcd(powerLR(a,e/q,n)-1n,n)===1n) {
          proofs.push(a.toString());good=true;break;
        }
      }
      if(!good) throw Error('unresolved calibration hit '+L);
    }
    raw.push([L,...proofs]);
  }
  return {lo,hi,primes,passes,raw};
}

if(require.main===module) {
  const lower=33333333334;
  const panels=[];
  for(let i=0;i<10;++i) panels.push(checkRange(lower+i*10000000,lower+(i+1)*10000000-1));
  console.log(JSON.stringify({panels,calibration:checkRange(lower,lower+499999,true),
    benchmark:bench(lower,lower+499999),independent:independentCalibration(lower,lower+24999)},null,2));
}
