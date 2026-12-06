"use strict";

function degreeEightCongruences() {
  function possibleRootOrders(prime, modulus) {
    const rows = [];
    for (let b = 1; b < modulus; b++) {
      if (b % prime === 0) continue;
      const profile = localRootProfile(8, b, prime);
      if (profile.values.some(v => profile.allowed.includes(v))) rows.push(b);
    }
    return rows;
  }
  function valuation(n, prime) {
    let count = 0;
    while (n % prime === 0) {
      n /= prime;
      count++;
    }
    return count;
  }
  const mod27 = possibleRootOrders(3, 27);
  const mod25 = possibleRootOrders(5, 25);
  const surviving = [];
  for (let b = 1; b < 2700; b += 2) {
    if (!mod27.includes(b % 27) || !mod25.includes(b % 25)) continue;
    let matches = true;
    for (const multiplier of [2, 4, 8]) {
      for (const sign of [-1, 1]) {
        const n = multiplier * b + sign;
        const v3 = valuation(n, 3), v5 = valuation(n, 5);
        if (v3 >= 3 || v5 >= 2) throw Error("uncertified valuation period");
        const jacobiIsNegative = n % 8 === 3 || n % 8 === 5;
        if ((v3 + v5) % 2 !== Number(jacobiIsNegative)) matches = false;
      }
    }
    if (matches) surviving.push(b);
  }
  if (surviving.join() !== "359,721,1979,2341") throw Error("degree-eight gate");
  return {mod27, mod25, modulus: 2700, surviving};
}

function localRootProfile(k,b,p){
  const g=k*b;
  let full=p;while(full<=k)full*=p;
  function inverse(a,n){let [s,t,r,q]=[1,0,a%n,n];while(q){const v=Math.floor(r/q);[s,t,r,q]=[t,s-v*t,q,r-v*q];}if(r!==1)throw Error("nonunit root order");return (s%n+n)%n;}
  const ib=inverse(b,full);
  function multiply(A,B){const a=Array(k+1).fill(0);for(let i=0;i<=k;i++)if(A[i])for(let j=0;i+j<=k;j++)if(B[j])a[i+j]=(a[i+j]+A[i]*B[j])%p;return a;}
  function power(A,n){let t=Array(k+1).fill(0);t[0]=1;while(n){if(n%2)t=multiply(t,A);A=multiply(A,A);n=Math.floor(n/2);}return t;}
  const base=Array(k+1).fill(0);base[0]=1;if(p-1<=k)base[p-1]=p-1;
  const blocks=power(base,Math.floor(g/p)%full);
  const values=new Set();
  for(let x=0;x<p;x++){let h=blocks.slice();
    for(let i=1;i<=g%p;i++)for(let j=k;j>0;j--)h[j]=(h[j]+(x+i)*h[j-1])%p;
    values.add(power(h,ib)[k]);}
  const allowed=[];let t=2%p;
  do{allowed.push(t);t=4*t%p;}while(t!==2%p);
  return {p,values:[...values].sort((a,b)=>a-b),allowed:allowed.sort((a,b)=>a-b)};
}

function neighborCensus(limit = 10000000) {
  const max = Math.floor(3 * limit / 2) + 2;
  if (max * max >= 2 ** 53) throw Error("modular products exceed exact integer range");
  const factor = new Uint32Array(max + 1);
  for (let p = 2; p <= max; p++) {
    if (factor[p]) continue;
    for (let n = p; n <= max; n += p) if (!factor[n]) factor[n] = p;
  }
  function factors(n) {
    const result = [];
    while (n > 1) {
      const p = factor[n];
      result.push(p);
      do { n /= p; } while (n % p === 0);
    }
    return result;
  }
  function power(x, n, p) {
    let v = 1;
    while (n > 0) {
      if (n % 2) v = (v * x) % p;
      x = (x * x) % p;
      n = Math.floor(n / 2);
    }
    return v;
  }
  function gcd(a, b) { while (b) [a, b] = [b, a % b]; return a; }
  function nonpower(p, d) { return power(2, (p-1) / gcd(d,p-1), p) !== 1; }
  function ternaryWitness(k,b) {
    // k is a power of two and 3 does not divide b.
    if (b%3===0) return false;
    const m=k/2;
    let modulus=3;
    while(modulus<=m) modulus*=3;
    const full=3*modulus, sign=(b*k)%3===1?1:-1;
    function inverse(a,n){
      let [s,t,r,q]=[1,0,a,n];
      while(q){const v=Math.floor(r/q);[s,t,r,q]=[t,s-v*t,q,r-v*q];}
      return (s%n+n)%n;
    }
    const inv=inverse(b,full);
    const t=((k-sign*inv)%full+full)%full/3;
    if(!Number.isInteger(t)) throw Error("ternary exponent");
    function chooseLucas(x,y){
      let z=1;
      while(y){const i=x%3,j=y%3;if(j>i)return 0;if(i===2&&j===1)z=3-z;
        x=Math.floor(x/3);y=Math.floor(y/3);}
      return z;
    }
    const first=chooseLucas(t,m), second=chooseLucas((t+modulus-1)%modulus,m);
    return first!==2 && second!==2; // m is even for every k here.
  }
  function witness(g, k, uniform) {
    const upper = uniform ? 4 : k / 2;
    for (let r = 1; r <= upper; r *= 2) for (const n of [g-r,g+r]) {
      for (const p of factors(n)) {
        const d = (uniform ? 8 : k) / r;
        if (p > k + 1 && nonpower(p,d)) return [p,r,d];
      }
    }
    return null;
  }
  const fixed = Object.fromEntries([2,4,8].map(d => [d,0]));
  const perms = [];
  for (const u of [1,3,5,7]) for (let t = 0; t < 8; t++) {
    if (t % 2 !== Number(u === 3 || u === 5)) continue;
    let excluded = 0;
    for (const d of [2,4,8]) {
      let has = false;
      for (let j = 0; j < d; j++) if ((u*j+t) % d === j) has = true;
      if (has) fixed[d]++;
      else excluded += 2;
    }
    perms.push({u,t,excluded});
  }
  if (fixed[2] !== 8 || fixed[4] !== 6 || fixed[8] !== 5 ||
      perms.reduce((s,p) => s+p.excluded,0) !== 58) throw Error("Galois test");
  const counts = {evenGaps:0, priorDegreeOrUnit:0, primeOfRootOrder:0,
                  threeShifts:0, moreDyadicShifts:0, ternaryLucas:0, smallPrimeResidues:0, unclassified:0};
  const examples = [], ternaryCases = [], residueWitnesses = [];
  for (let g=2;g<=limit;g+=2) {
    counts.evenGaps++;
    const k = g & -g, b=g/k;
    if (b===1 || [2,4,16,1024].includes(k)) {counts.priorDegreeOrUnit++; continue;}
    if (factors(b).some(p => k % (p-1) === 0)) {counts.primeOfRootOrder++; continue;}
    if (witness(g,k,true)) {counts.threeShifts++; continue;}
    if (witness(g,k,false)) {counts.moreDyadicShifts++; continue;}
    if (ternaryWitness(k,b)) {counts.ternaryLucas++; if (ternaryCases.length < 100) ternaryCases.push({g,k,b}); continue;}
    const residualPrime = [5,11].find(p => {
      if (b % p === 0 || k !== 8) return false;
      const profile = localRootProfile(k,b,p);
      if (profile.values.some(v => profile.allowed.includes(v))) return false;
      residueWitnesses.push({g,k,b,...profile}); return true;
    });
    if (residualPrime) {counts.smallPrimeResidues++; continue;}
    counts.unclassified++;
    if (examples.length<20) examples.push({g,k,b});
  }
  const accounted = Object.entries(counts).filter(([k])=>k!=="evenGaps")
    .reduce((sum,[,v])=>sum+v,0);
  if (accounted!==counts.evenGaps) throw Error("census partition");
  let directRows = 0, directResidues=0;
  for (const k of [8,16,32]) for (let b=3;b<=45;b+=2) {
    for (let r=1;r<=k/2;r*=2) for (const sign of [-1,1]) {
      for (const p of factors(b*k-sign*r)) {
        if(p<=k+1 || p>190) continue;
        // Direct root coefficients from b A S' = A' S, using all bk integer factors.
        const a=Array(k+1).fill(0);a[0]=1;
        for(let i=1;i<=b*k;i++) for(let j=Math.min(i,k);j>0;j--)
            a[j]=(a[j]+i*a[j-1])%p;
        const c=[1];
        for(let n=1;n<=k;n++){
          let z=0;
          for(let j=1;j<=n;j++) z=(z+((b+1)*j-b*n)*a[j]*c[n-j])%p;
          c.push((((z+p)%p)*power((b*n)%p,p-2,p))%p);
        }
        for(let x=0;x<p;x++){
          let actual=0, prod=1;
          for(const cc of c) actual=(actual*x+cc)%p;
          for(let j=1;j<=r;j++){
            const value = sign===1 ? x+j : x-r+j;
            prod=prod*((value%p+p)%p)%p;
          }
          if(actual!==power(prod,k/r,p)) throw Error("local formula "+[k,b,r,sign,p,x]);
          directResidues++;
        }
        directRows++;
      }
    }
  }
  return {limit,degreeEight:degreeEightCongruences(),fixedPermutations:fixed,actionCount:perms.length,
          forbiddenResidueSum:58,sieveDimension:"29/8",counts,
          ternaryCases,residueWitnesses,firstUnclassified:examples,directRows,directResidues};
}

const report = neighborCensus();
if (report.counts.unclassified !== 0 || report.counts.evenGaps !== 5000000 ||
    report.directRows !== 284 || report.directResidues !== 18680) {
  throw new Error("the archived terminal-gap theorem was not reproduced");
}
process.stdout.write(JSON.stringify(report, null, 2) + "\n");
