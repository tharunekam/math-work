"use strict";

// Verify a proposed finite catalogue without invoking its generating heap
// or its primality oracle. Present labels use trial division by every
// prime through sqrt(p); absent labels require a divisor or a Fermat witness.
function verifyClosure(rows, root, cap) {
  const ls = rows.filter(([p])=>p<=cap), max = Math.floor(Math.sqrt(cap))+1;
  const composite = new Uint8Array(max+1), primes = [];
  for(let i=2;i<=max;i++) {
    if(composite[i]) continue;
    primes.push(i);
    for(let j=i*i;j<=max;j+=i) composite[j]=1;
  }
  function proper(n, last) {
    for(const f of primes) {
      if(f*f>n || f>last) break;
      if(n%f===0) return f;
    }
    return 0;
  }
  function fermat2(n) {
    let a=2n, pow=BigInt(n)-1n, val=1n, mod=BigInt(n);
    while(pow) {
      if(pow&1n) val=val*a%mod;
      a=a*a%mod;
      pow>>=1n;
    }
    return val!==1n;
  }
  const graph = new Map(), initial = new Set(root.X);
  let born=0;
  for(const [p,k,j,parents] of ls) {
    if(graph.has(p) || !(p>=2) || proper(p,Infinity)) throw Error("Nonprime or repeated label "+p);
    let factors=1n, mask=0;
    for(const q of parents) {
      const obj=graph.get(q);
      if(!(q<p) || !obj || mask&obj.mask) throw Error("Incompatible or missing predecessor");
      factors*=BigInt(q);
      mask|=obj.mask;
    }
    if(initial.has(p)) {
      if(k||j||parents.length) throw Error("Invalid initial token");
    } else if(p<=root.b || j!==0 || k<1 || (2n**BigInt(k))*factors!==BigInt(p+1)) {
      throw Error("Incorrect transition at "+p);
    }
    if(!parents.length) mask=2**born++;
    if(born>=31) throw Error("32-bit mask limit");
    graph.set(p,{k,mask,parents});
  }
  for (const p of initial) if (!graph.has(p)) throw Error("Missing root token");
  let subsets=0, queries=0, factored=0, fermat=0, present=0;
  const labels=[...graph.keys()].sort((a,b)=>a-b), parents=[];
  function extend(start, product, used) {
    subsets++;
    for(let k=1, val=2*product;val<=cap+1;k++, val*=2) {
      const q=val-1;
      if(q<=root.b)continue;
      queries++;
      if(graph.has(q)) {
        const row=graph.get(q);
        if(k!==row.k || parents.length!==row.parents.length || row.parents.some(p=>!parents.includes(p))) {
          throw Error("Different recipe for "+q);
        }
        present++;
      } else if(proper(q,251)) factored++;
      else if(fermat2(q)) fermat++;
      else if(proper(q,Infinity)) factored++;
      else throw Error("Missing prime "+q);
    }
    const maxFactor=Math.floor((cap+1)/(2*product));
    for(let i=start;i<labels.length;i++) {
      const q=labels[i];
      if(q>maxFactor) break;
      const mask=graph.get(q).mask;
      if(used&mask) continue;
      parents.push(q);
      extend(i+1,product*q,used|mask);
      parents.pop();
    }
  }
  extend(0,1,0);
  if(present!==ls.length-initial.size || queries!==present+factored+fermat) {
    throw Error("Incomplete saturation count");
  }
  return {root:root.b,ceiling:cap,verifiedPrimeLabels:ls.length-initial.size,
    allCompatibleSubsets:subsets,allCandidateTests:queries,coveredPrimeRecipes:present,
    rejectedByProperDivisor:factored,rejectedByFermatWitness:fermat};
}
module.exports={verifyClosure};