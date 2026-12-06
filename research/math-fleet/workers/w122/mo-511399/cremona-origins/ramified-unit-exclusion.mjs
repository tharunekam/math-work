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
  if (D%4n!==2n) throw Error('Expected a radicand with 2 exactly dividing it');
  const primes = certificate.primes.map(BigInt);
  if (new Set(primes).size<3 || primes.some(p => p<=2n || D%p!==0n || D%(p*p)===0n ||
      factors(p).length!==1 || factors(p)[0][0]!==p))
    throw Error('Invalid ramified primes');
  const rows = new Map(certificate.steps.map(([index,exponent])=>[index,BigInt(exponent)]));
  if (rows.size!==certificate.steps.length || !rows.size ||
      [...rows.keys()].some(index=>!Number.isSafeInteger(index)||index<1))
    throw Error('Invalid convergent labels');
  const split = new Map(), ramified = new Map(), last = Math.max(...rows.keys());
  const h = sqrtFloor(D);
  let p=0n, q=1n;
  for (let index=1; index<=last; index++) {
    const quotient=(h+p)/q;
    p=quotient*q-p;
    if ((D-p*p)%q!==0n) throw Error('Incomplete continued fraction quotient');
    q=(D-p*p)/q;
    if (!rows.has(index)) continue;
    const exponent=rows.get(index);
    for (const [prime,e] of factors(q)) {
      if (D%prime===0n) {
        if (D%(prime*prime)===0n || e!==1n) throw Error('Non-simple ramification');
        ramified.set(prime,(ramified.get(prime)||0n)+exponent);
      } else {
        const root=p%prime;
        if (prime===2n || (root*root-D)%prime!==0n) throw Error('Invalid split orientation');
        const signed = root<=prime-root ? e : -e;
        split.set(prime,(split.get(prime)||0n)+signed*exponent);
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
  if (constant(unit) || constant(wanted) || constant(unit.map((x,i)=>x*wanted[i])))
    throw Error('Compatible signatures');
  return {convergents:rows.size,last,unit,wanted};
}
