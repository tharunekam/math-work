// Re-enumerate all subsets against a fixed graph using positive primality/compositeness checks.
"use strict";
const {generateForest} = require("./sharp-full-depth.cjs");

function verifyClosedCatalogue(rows, ceiling) {
  const primes = [2];
  for (let n = 3; n * n <= ceiling + 1; n += 2) {
    let prime = true;
    for (const q of primes) {
      if (q*q > n) break;
      if (n%q === 0) {prime = false;break;}
    }
    if (prime) primes.push(n);
  }
  function divisor(n) {
    for (const q of primes) {
      if (q*q > n) return 0;
      if (n%q === 0) return q;
    }
    return 0;
  }
  const byPrime = new Map(), atoms = [], birth = [];
  let previous = 0;
  for (const [p,k,j,parents,claimedMask,claimedCost,claimedSize] of rows) {
    if (p>ceiling)break;
    if (p<=previous||divisor(p))throw Error("Invalid prime order or primality "+p);
    previous=p;
    let closure = new Set(), origins=new Set(), cost=j;
    if (p<=43) {
      if (![13,19,31,43].includes(p)||parents.length||claimedSize!==0) throw Error("Unexpected initial token");
      origins.add(p); birth.push(p);
    } else {
      if(k<1||j<0||j>2) throw Error("Bad exponents");
      let product=(2**k)*(3**j);
      for(const q of parents) {
        const child=byPrime.get(q);
        if(!child||q>=p)throw Error("Unavailable earlier prime");
        for(const a of child.closure){if(closure.has(a))throw Error("Duplicate ancestor");closure.add(a);}
        for(const a of child.origins){if(origins.has(a))throw Error("Duplicate origin");origins.add(a);}
        cost+=child.cost;
        product*=q;
      }
      if(product!==p+1||cost>2)throw Error("Numerical recipe mismatch");
      if(!parents.length){origins.add(p);birth.push(p);}
      closure.add(p);
    }
    const mask=[...origins].reduce((a,o)=>a+(2**birth.indexOf(o)),0);
    if(mask!==claimedMask||cost!==claimedCost||closure.size!==claimedSize)throw Error("Derived attributes disagree");
    const t={p,k,j,parents:parents.slice().sort((a,b)=>a-b),mask,cost,closure,origins};
    atoms.push(t);byPrime.set(p,t);
  }
  const verified=new Set(),chosen=[];
  let composites=0,queries=0,subsets=0,divisorSum=0n,inputSum=0n;
  function enumerate(first,product,mask,cost) {
    subsets++;
    for(let j=0,odd=product;cost+j<=2;j++,odd*=3) {
      for(let k=1,n=2*odd;n<=ceiling+1;k++,n*=2) {
        const p=n-1;
        if(p<=43)continue;
        queries++;
        const t=byPrime.get(p);
        if(t) {
          if(t.k!==k||t.j!==j||t.parents.length!==chosen.length||chosen.some((q,i)=>t.parents[i]!==q)) {
            throw Error("Proposed prime has different unique factorization "+p);
          }
          if(verified.has(p))throw Error("Repeated factorization "+p);
          verified.add(p);
        } else {
          const d=divisor(p);
          if(!(1<d&&d<p&&p%d===0))throw Error("Missing feasible prime "+p);
          composites++;divisorSum+=BigInt(d);inputSum+=BigInt(p);
        }
      }
    }
    for(let i=first;i<atoms.length;i++) {
      const t=atoms[i];
      if(product*t.p>(ceiling+1)/2)break;
      if((mask&t.mask)!==0||cost+t.cost>2)continue;
      chosen.push(t.p);
      enumerate(i+1,product*t.p,mask|t.mask,cost+t.cost);
      chosen.pop();
    }
  }
  enumerate(0,1,0,0);
  if(verified.size!==atoms.length-4)throw Error("An input prime was never generated from its recorded predecessors.");
  return {ceiling,origins:birth,checkedAddedPrimes:verified.size,checkedOrdinarySubsets:subsets,
    candidateChecks:queries,compositesWithProperDivisor:composites,
    compositeSum:String(inputSum),properDivisorSum:String(divisorSum),largestPrime:previous};
}

if (require.main === module) {
  const ceiling = Number(process.argv[2] ?? 4115825761);
  if (!Number.isSafeInteger(ceiling) || ceiling < 47 || ceiling >= 2**32) throw Error("Invalid finite ceiling");
  const graph = generateForest(ceiling);
  const rows = [...graph.nodes].map(([p,row]) => [p,row.k ?? 0,row.j ?? 0,row.parents,
    Number(row.mask),row.cost,row.size]);
  process.stdout.write(JSON.stringify(verifyClosedCatalogue(rows,ceiling),null,2)+"\n");
}
module.exports = {verifyClosedCatalogue};
