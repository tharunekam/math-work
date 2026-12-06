import { verifyCyclicUnitClasses } from './cyclic-unit-classes.mjs';
// A signed relation among convergents of sqrt(D) produces a norm-one unit.
function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a < 0n ? -a : a;
}
function sqrtFloor(n) {
  let x = 1n << BigInt(Math.ceil(n.toString(2).length/2));
  for (;;) { const y = (x+n/x)/2n; if (y >= x) return x; x = y; }
}
function factors(q) {
  const result = [];
  for (let p=2n; p*p<=q; p += p===2n ? 1n : 2n) {
    if (q%p) continue;
    let e=0n;
    do { q/=p; e++; } while (q%p===0n);
    result.push([p,e]);
  }
  if (q>1n) result.push([q,1n]);
  return result;
}
export function verifyRamifiedUnitExclusion(field,twist,certificate) {
  const [a,b] = field.coefficients, {D,k} = field;
  if (a!==1n || b%2n!==1n || field.slope!==b || field.intercept!==(b+1n)/2n ||
      k!==(b-1n)/2n || k<=0n || D!==b*twist[2] || twist[0]%k!==0n || gcd(k,D)!==1n)
    throw Error('Pell point need not yield an integral unit');
  if (D%4n!==2n && D%4n!==3n) throw Error('Unsupported 2-adic radicand');
  const primes = certificate.primes.map(BigInt);
  if (new Set(primes).size<3 || primes.some(p => p<=2n || D%p!==0n || D%(p*p)===0n ||
      factors(p).length!==1 || factors(p)[0][0]!==p))
    throw Error('Invalid ramified primes');
  const groups=new Map();
  for (const step of certificate.steps) {
    if (step.length!==2 && step.length!==3) throw Error('Invalid relation term');
    const divisor=step.length===2 ? 1n : BigInt(step[0]);
    const index=step[step.length-2], exponent=BigInt(step[step.length-1]);
    if (divisor<=0n || D%divisor!==0n || !Number.isSafeInteger(index) || index<1)
      throw Error('Invalid convergent label');
    if (!groups.has(divisor)) groups.set(divisor,new Map());
    const rows=groups.get(divisor);
    if (rows.has(index)) throw Error('Duplicate term');
    rows.set(index,exponent);
  }
  if (!groups.size) throw Error('Empty unit relation');
  const split=new Map(), ramified=new Map();
  const h=sqrtFloor(D);
  let largest=0;
  for (const [divisor,rows] of groups) {
    let p=0n, q=divisor;
    const last=Math.max(...rows.keys()), divisorFactors=factors(divisor);
    largest=Math.max(largest,last);
    for (let index=1; index<=last; index++) {
      const quotient=(h+p)/q;
      p=quotient*q-p;
      if ((D-p*p)%q!==0n) throw Error('Incomplete continued fraction quotient');
      q=(D-p*p)/q;
      if (!rows.has(index)) continue;
      const exponent=rows.get(index);
      for (const [prime,e] of [...divisorFactors,...factors(q)]) {
        if (prime===2n && D%4n===3n) continue;
        if (D%prime===0n) {
          if (D%(prime*prime)===0n) throw Error('Non-simple ramification');
          ramified.set(prime,(ramified.get(prime)||0n)+e*exponent);
        } else {
          const root=p%prime;
          if (prime===2n || (root*root-D)%prime!==0n) throw Error('Invalid split orientation');
          const signed=root<=prime-root ? e : -e;
          split.set(prime,(split.get(prime)||0n)+signed*exponent);
        }
      }
    }
  }
  if ([...split.values()].some(v=>v!==0n)) throw Error('Unbalanced split valuations');
  const unit=primes.map(p=>(ramified.get(p)||0n)%2n!==0n ? -1 : 1);
  const wanted=primes.map(p=>{
    if (b%p===0n || twist[0]%p===0n) return -1;
    if (twist[1]%p===0n) return 1;
    throw Error('Undetermined trace at a ramified prime');
  });
  const constant=v=>v.every(x=>x===v[0]);
  if (constant(unit) || constant(wanted)) throw Error('A sign vector is constant');
  const quotient=unit.map((x,i)=>x*wanted[i]);
  if (constant(quotient)) {
    if (!certificate.tests) throw Error('Compatible signatures');
    verifyCyclicUnitClasses(field,twist,certificate,quotient[0]===-1);
  }
  return {convergents:certificate.steps.length,last:largest,unit,wanted};
}
