// node rational-output-finite-support.mjs
const largePrime = 56598313;
const allowedGrids = [1,3,7,9,11,13];

function factors(n) {
  const primes = [];
  for (let p=2; p*p<=n; p++) {
    if (n%p) continue;
    primes.push(p);
    while (n%p===0) n/=p;
  }
  if (n>1) primes.push(n);
  return primes;
}
function gcd(a,b) {
  while (b!==0) [a,b]=[b,a%b];
  return a;
}
function valuation(n,p) {
  let t=0;
  while (n%p===0) { n/=p; t++; }
  return t;
}
function lcm(a,b) {
  const value=a/gcd(a,b)*b;
  if (!Number.isSafeInteger(value)) throw new Error("order bound exceeds exact range");
  return value;
}
function power(a,e,m) {
  let y=1n;
  while (e>0n) {
    if (e&1n) y=y*a%m;
    a=a*a%m;
    e>>=1n;
  }
  return y;
}
function order(p) {
  let d=p-1;
  for (const ell of factors(p-1)) {
    while (d%ell===0 && power(10n,BigInt(d/ell),BigInt(p))===1n) d/=ell;
  }
  return d;
}
function primeData(p) {
  const P=BigInt(p), d=order(p), z=power(10n,BigInt(d),P**3n);
  if (z===1n || (z-1n)%P!==0n) throw new Error("prime-level valuation not one or two");
  const w=(z-1n)%(P*P)===0n ? 2:1;
  return {p,order:d,w,orderPowerModCube:z.toString()};
}
function candidates(m) {
  const support=new Set([3,487,largePrime,...factors(m)]);
  for (const p of support) {
    for (const ell of factors(p-1)) if (ell!==2 && ell!==5) support.add(ell);
  }
  const data=Array.from(support).sort((a,b)=>a-b).map(primeData);
  const majorant=data.reduce((a,s)=>lcm(a,s.order),1);
  const powers=data.map(s=>Math.floor((s.w+valuation(majorant,s.p)+valuation(m,s.p))/2));
  const results=[];
  function visit(i,exponents,q,d) {
    if (i===data.length) {
      let actualGrid=1n;
      for (let j=0;j<data.length;j++) {
        const {p,w}=data[j];
        actualGrid*=BigInt(p)**BigInt(Math.max(0,2*exponents[j]-w-valuation(d,p)));
      }
      if (actualGrid===BigInt(m)) results.push(q);
      return;
    }
    const {p,order}=data[i];
    const minimum=(m%p===0 || p===largePrime) ? 1:0;
    for (let a=minimum;a<=powers[i];a++) {
      visit(i+1,[...exponents,a],q*BigInt(p)**BigInt(a),a===0 ? d:lcm(d,order));
    }
  }
  visit(0,[],1n,1);
  results.sort((a,b)=>a===b?0:a<b?-1:1);
  return {m,count:results.length,maximum:results.at(-1)?.toString()??null,
    denominators:results.map(String),majorant,data,exponentCeilings:powers};
}
const grids=allowedGrids.map(candidates);
const all=grids.flatMap(row=>row.denominators);
if (new Set(all).size!==all.length) throw new Error("duplicate candidate");
const excluded=new Set([1n,3n,7n,9n].map(c=>(c*BigInt(largePrime)).toString()));
const unresolved=all.filter(n=>!excluded.has(n));
console.log(JSON.stringify({largePrime,grids,arithmeticCandidates:all.length,
  remainingAfterPublishedTests:unresolved.length},null,2));
