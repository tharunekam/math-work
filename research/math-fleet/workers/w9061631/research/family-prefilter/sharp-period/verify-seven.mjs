import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const [bankFile,certificateFile]=process.argv.slice(2);
const bank=JSON.parse(readFileSync(bankFile,'utf8')), cert=JSON.parse(readFileSync(certificateFile,'utf8'));
if(createHash('sha256').update(JSON.stringify(bank)).digest('hex')!==cert.bankCanonicalSHA256) throw Error('Bank digest');

function verifyAntichain(bank, cert) {
  function gcd(a,b) { return b === 0n ? a : gcd(b,a%b); }
  function primeFactors(n) {
    const factors = [];
    for (let p=2; p<=n; p++) {
      if (n%p) continue;
      let exponent=0;
      while (n%p===0) { n/=p; exponent++; }
      factors.push([p,exponent]);
    }
    return factors;
  }
  const reduced = bank.map(([a,d,f]) => {
    if (a<1 || d<1 || f<1 || (5*a*a*d+1)%f) throw Error('Invalid positive family');
    const m=5*a*d, q=m/Number(gcd(BigInt(m),278460n));
    let r=0;
    while(r<q && (278460*r+1+f)%m) r++;
    if (r===q) throw Error('Empty reduced class');
    return {q,r};
  });
  const mandatory = new Set();
  for (const rule of reduced) {
    const factors=primeFactors(rule.q);
    if (factors.length===1) mandatory.add(factors[0][0]);
  }
  const B=[...mandatory].reduce((t,p)=>t*BigInt(p),1n);
  if (mandatory.size!==296 || B!==BigInt(cert.mandatoryProduct)) throw Error('Mandatory product');
  const primes=cert.coordinatePrimes, hi=cert.maximumExponents, lo=cert.minimumExponents;
  if (new Set(primes).size!==primes.length || primes.some(p=>primeFactors(p)[0][0]!==p)) throw Error('Coordinate labels');
  if (lo.length!==hi.length || lo.length!==primes.length || lo.some((x,i)=>x!==(mandatory.has(primes[i])?1:0) || x>hi[i])) throw Error('Invalid normalization');
  const asProduct=xs=>xs.reduce((n,v,i)=>n*BigInt(primes[i])**BigInt(v),1n);
  const full=asProduct(hi), baseline=B/asProduct(lo);
  if (baseline*asProduct(lo)!== B) throw Error('Mandatory baseline');
  function vectorDivides(a,b) { return a.every((e,i)=>e<=b[i]); }
  const winnerVectors = cert.minimal.map(row=>{
    const p=BigInt(row.period), x=BigInt(row.start);
    if (x<0n || x>=p || p<=0n) throw Error('Improper CRT starting residue');
    for (const {q,r} of reduced) {
      const g=gcd(p,BigInt(q));
      if (x%g===BigInt(r)%g) throw Error('A claimed feasible period hits a family');
    }
    const exponents=primes.map(prime=>{
      let n=p, e=0, v=BigInt(prime);
      while(n%v===0n){n/=v;e++}
      return e;
    });
    if (baseline*asProduct(exponents)!==p || !vectorDivides(lo,exponents) || !vectorDivides(exponents,hi)) throw Error('Winner outside the normalization');
    return exponents;
  });
  for (let i=0;i<winnerVectors.length;i++) for (let j=0;j<i;j++) {
    if (vectorDivides(winnerVectors[i],winnerVectors[j]) || vectorDivides(winnerVectors[j],winnerVectors[i])) throw Error('Comparable winners');
  }

  // After inserting a forbidden upward cone, every remaining vector under an
  // old maximum is either under that maximum, or deficient in a winner coordinate.
  // Enumerate these alternatives and discard those dominated by another.
  let maxima=[hi];
  for (const winner of winnerVectors) {
    let lower=[];
    for (const top of maxima) {
      if (!vectorDivides(winner,top)) { lower.push(top); continue; }
      for (let j=0;j<primes.length;j++) {
        if (winner[j]===lo[j]) continue;
        const child=top.slice();
        child[j]=winner[j]-1;
        lower.push(child);
      }
    }
    lower=[...new Map(lower.map(v=>[v.join(','),v])).values()];
    maxima=lower.filter(v=>!lower.some(w=>v!==w && vectorDivides(v,w)));
  }
  const required=new Set(maxima.map(v=>v.join(',')));
  let sites=0, usedFamilies=new Set(), largestPeriod=0;
  for (const block of cert.maximalExcluded) {
    if (!required.delete(block.powers.join(','))) throw Error('Missing or duplicated maximal pattern');
    const M=asProduct(block.powers), sitesCovered=new Uint8Array(block.period);
    for (const [g,r,index] of block.classes) {
      const z=reduced[index];
      if (!z || full%BigInt(z.q) || BigInt(g)!==gcd(M,BigInt(z.q)) ||
          g<1 || z.r%g!==r || r<0 || r>=g || block.period%g) throw Error('Invalid blocking congruence');
      usedFamilies.add(index);
      for (let k=r;k<block.period;k+=g) sitesCovered[k]=1;
    }
    if (sitesCovered.includes(0)) throw Error('Uncovered residue of an excluded top');
    sites+=block.period;largestPeriod=Math.max(largestPeriod,block.period);
  }
  if (required.size) throw Error('Uncertified maximal excluded pattern');
  const periods=cert.minimal.map(x=>BigInt(x.period));
  if (String(periods.reduce(gcd))!==cert.gcdOfAllFeasiblePeriods ||
      String(periods.reduce((x,y)=>x/gcd(x,y)*y,1n))!==cert.lcmOfMinimalPeriods) throw Error('GCD/lcm discrepancy');
  return {originalFamilies:reduced.length,purePrimeRequirements:mandatory.size,minimalPeriods:periods.length,
    maximalExcludedPatterns:maxima.length,blockingFamilyCount:usedFamilies.size,blockingResidueChecks:sites,largestBlockingPeriod:largestPeriod,
    minimumDecimalDigits:String(periods[0]).length,allSevenConcreteStarts:true};
}
console.log(JSON.stringify(verifyAntichain(bank,cert)));
