import assert from 'node:assert/strict';

function gcd(a,b) {
  while (b !== 0) { const remainder=a%b; a=b; b=remainder; }
  return a;
}

// A unit deficit gives infinitely many common odd primes by Dirichlet's theorem.
// Each retained class requires a separate complete-period check below.
function search(limit, includeThree, maxIndex) {
  const remaining=Array(maxIndex+1).fill(0);
  const exceptions=[];
  let classes=0;
  for (let m=2;m<=limit;m+=2) {
    const unit=Array.from({length:m}, (_,r) => gcd(r,m)===1);
    let rows=[];
    for (let a=0;a<m;a+=2) {
      ++classes;
      if (!includeThree || !unit[(a+3*m-3)%m]) rows.push(a);
    }
    remaining[0]+=rows.length;
    let f=0, next=1;
    for (let t=0;t<=maxIndex;++t) {
      if (t>=4 && t%3!==0 && rows.length) {
        const h=(f*f)%m;
        rows=rows.filter(a => !unit[(a+m-h)%m]);
      }
      if (t>0) remaining[t]+=rows.length;
      [f,next]=[next,(f+next)%m];
    }
    if (rows.length) exceptions.push({modulus:m,residues:rows});
  }
  return {limit,classes,exceptions,remaining:remaining.flatMap((count,t) =>
    t===0 || count!==remaining[t-1] ? [{t,count}] : [])};
}
function fullOrbit(m, a) {
  const primes=[];
  for(let q=3;q<=m;q+=2) {
    if (m%q===0 && Array.from({length:Math.max(0,Math.floor(Math.sqrt(q))-1)},(_,j)=>j+2).every(d=>q%d!==0)) primes.push(q);
  }
  let f=0, next=1, period=0;
  const units=new Set(), exceptions=new Set();
  do {
    if (period%3!==0) {
      const r=(a+m-(f*f)%m)%m;
      if (gcd(r,m)===1) units.add(period);
      for (const p of primes) if (p%m===r) exceptions.add(p);
    }
    [f,next]=[next,(f+next)%m];
    ++period;
  } while (f!==0 || next!==1 || period%3!==0);
  return {m,a,period,unitIndices:[...units],possibleSquarePrimes:[...exceptions],
    fixedDeficitIsUnit:gcd((a+3*m-3)%m,m)===1,
    fixedDeficitPrimeExceptions:primes.filter(p=>(p+3)%m===a)};
}
const firstZeroDensity=search(966,false,56);
const firstEmpty=search(4830,true,35);
assert.deepEqual(firstZeroDensity.exceptions,[{modulus:966,residues:[142,952]}]);
assert.deepEqual(firstEmpty.exceptions,[{modulus:4830,residues:[1108,1918]}]);
const exact=[[966,142],[966,952],[4830,1108],[4830,1918]].map(([m,a])=>fullOrbit(m,a));
for (const z of exact) {
  assert.deepEqual(z.unitIndices,[]);
  assert.deepEqual(z.possibleSquarePrimes,[]);
  assert.equal(z.fixedDeficitIsUnit,z.m===966);
  assert.deepEqual(z.fixedDeficitPrimeExceptions,[]);
}
console.log(JSON.stringify({firstZeroDensity,firstEmpty,exact},null,2));
