"use strict";

// Exact Fermat weights and CRT-kernel checks for RankResidueCubeMismatch.md.
function insist(ok, message) {
  if (!ok) throw new Error(message);
}
function table(p) {
  const roots = Array(p).fill(0);
  const cube = Array.from({length:p}, (_,i) => i**3 % p);
  for (let i=1; i<p; ++i) ++roots[cube[i]];
  let nonzero = 0;
  for (let i=1; i<p; ++i) nonzero += roots[(2*p-1-cube[i]) % p];
  const D = 3*(p-1)*nonzero;
  const oneZero = p*p*nonzero, allNonzero = 3*p*p*(p-3);
  insist(D>0 && Math.max(oneZero, allNonzero)<p*D, "prime lacks a strict saving");
  function weight(x,y,z) {
    if ((cube[x]+cube[y]+cube[z]) % p) return 0;
    const zeros = Number(x===0)+Number(y===0)+Number(z===0);
    return zeros===0 ? allNonzero : zeros===1 ? oneZero : 0;
  }
  for (let x=0; x<p; ++x) {
    let total=0;
    for (let y=0; y<p; ++y) {
      const target=(2*p-cube[x]-cube[y])%p;
      const oneZeroXY=Number(x===0)+Number(y===0);
      total += roots[target]*(oneZeroXY===0 ? allNonzero : oneZeroXY===1 ? oneZero : 0);
      if (target===0 && oneZeroXY===0) total += oneZero;
    }
    insist(total===p*p*D, "unbalanced Fermat marginal");
  }
  return {p,D,oneZero,allNonzero,cube,weight};
}
const primes = [19,73,97,103,151,163,181,211,223,229,307,349,373,397];
const charts = primes.map(table);
const row = [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826];
let checked = 0, kernelTuples=0, triples=0;
for (const take of [[charts[0]], [charts[1]], [charts[0],charts[1]], [charts[0],charts[2]]]) {
  const delta = take.reduce((a,t)=>a*t.p,1);
  const denom = take.reduce((a,t)=>a*BigInt(t.D),1n);
  const N = Math.max(delta,row.length);
  for (const relabel of [0,1,2]) {
    const indices = Array.from({length:row.length},(_,i)=>i+1);
    const permutations = take.map(({p}) => {
      const arr=Array.from({length:p},(_,i)=>i);
      if(relabel===1) arr.reverse();
      if(relabel===2) {
        for(let i=p-1; i>0; --i) {
          const j=(17*i*i+3)%(i+1);
          [arr[i],arr[j]]=[arr[j],arr[i]];
        }
      }
      return arr;
    });
    const sites=indices.map((n, i)=>{
      const wanted=take.map((t,j)=>(3*t.cube[permutations[j][n%t.p]]+7)%t.p);
      let r=0;
      while (!take.every((t,j)=>r%t.p===wanted[j])) ++r;
      insist(r<delta,"CRT failed");
      return 4*delta*row[i]+r;
    });
    const sums=new Set();
    for(let i=0;i<sites.length;++i)for(let j=0;j<=i;++j)for(let k=0;k<=j;++k){
      const a=sites[i]+sites[j]+sites[k];
      insist(!sums.has(a),"B3 collision");
      sums.add(a); ++triples;
    }
    let signed=0n;
    for(const i of indices)for(const j of indices)for(const k of indices){
      let w=1n;
      take.forEach((t,l)=>{
        const P=permutations[l];
        w*=BigInt(t.D+t.weight(P[i%t.p],P[j%t.p],P[k%t.p]));
      });
      signed+=w; ++kernelTuples;
    }
    const m=BigInt(indices.length), span=Math.max(...sites)-Math.min(...sites);
    insist(signed*BigInt(2*N)**6n >= (2n**BigInt(take.length))*m**9n*denom,
           "rank entropy lower bound");
    const cap=take.reduce((a,t)=>a*BigInt(t.p*t.D+Math.max(t.oneZero,t.allNonzero)),1n);
    insist(BigInt(delta)*signed <= 6n*BigInt(3*span+1+delta)*cap,
           "physical CRT upper bound");
    ++checked;
  }
}
console.log(JSON.stringify({primes:primes.length, balancedRows:primes.reduce((a,b)=>a+b,0),
                            rankModels:checked,kernelTuples, unorderedTriples:triples}));
