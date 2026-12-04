/*
Hou-Zeng A154404 on exact Fibonacci targets and small Catalan offsets

Run: node structured-fibonacci.mjs > structured-fibonacci-counts.csv
Expected 611 data records, m=68..114, j=0..12, N=F_m for j=0 and N=F_m+C_j
for j>=1. The j=0 notation designates the unshifted family; C_0 itself is 1.
Every N exceeds 5*10^13. Enumerate all s>=2,t>=1 with F_s+C_t+3<=N.
The registered sequence counts index pairs, including pairs with equal sums.
Columns matched and same count pairs with t=j, and with t=j and
s congruent to m modulo 2, respectively. The off column counts t!=j,
and the remaining columns supply pairs giving the least primes in each group.

Every positive residual actually tested is below 318665857834031151167461,
the smallest odd composite that is a strong pseudoprime to the first twelve
prime bases by Sorenson and Webster, Theorem 1.1, Math. Comp. 86 (2017),
985-1003, https://doi.org/10.1090/mcom/3134. Hence testing the twelve bases
is deterministic on this domain. All recurrence, comparisons and modular
arithmetic for the candidates use exact BigInt.

Matched row. For m>s with m,s of the same parity, write u=(m+s)/2,
v=(m-s)/2. With Lucas numbers L_h, the addition identities give
F_m-F_s=F_v L_u if v is even and F_m-F_s=F_u L_v if v is odd.
For m>=68 and v>=3, both factors exceed 1. This excludes same-parity
matched hits at distance at least 6. The case s=m gives residual 0.
For the same row, oddness of F_m-F_s instead requires exactly one of m,s
to be divisible by 3, since F_k is even exactly when 3 divides k.
The factorization supplies no exclusion for t!=j; there the residual is
F_m-F_s+C_j-C_t. For the pure family j=0 there is no matched Catalan row.

If C_j-C_t is any odd prime for some 1<=t<j, then taking s=m represents
every F_m+C_j, for all m>=2. For j<=12 a witness (j,t,p) for every qualifying
offset is (3,2,3), (4,1,13), (5,1,41), (6,1,131), (8,1,1429), (9,1,4861).
The exact tested grid has 24..134 representations per input. Its minimum
24 occurs at F_68+2; 23 come from other rows. Of the 564 positive-offset
inputs, 156 have no matched-row representation. Each still has a witness.
This finite grid does not determine any larger index or the conjecture.
*/

function structuredFibonacciSearch(first,last,lastCatalan) {
  const limit=318665857834031151167461n,bases=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
  const small=[];for(let p=2;p<=211;p++)if(small.every(v=>p%Number(v)))small.push(BigInt(p));
  function prime(n) {
    if(n<2n)return false;
    if(n>=limit)throw Error("primality threshold");
    for(const p of small)if(n%p===0n)return n===p;
    let e=n-1n,k=0;while(!(e&1n)){e>>=1n;k++;}
    for(const base of bases){
      let witness=base,d=e,x=1n;while(d){if(d&1n)x=x*witness%n;witness=witness*witness%n;d>>=1n;}
      if(x===1n||x===n-1n)continue;
      let ok=false;for(let j=1;j<k;j++){x=x*x%n;if(x===n-1n){ok=true;break;}}
      if(!ok)return false;
    }
    return true;
  }
  const F=[0n,1n];while(F.at(-1)<=limit)F.push(F.at(-1)+F.at(-2));const C=[1n];while(C.at(-1)<=limit){const t=BigInt(C.length-1);C.push(C.at(-1)*2n*(2n*t+1n)/(t+2n));}
  const forced=[];
  for(let j=1;j<=lastCatalan;j++){let hits=[];for(let t=1;t<j;t++){const p=C[j]-C[t];if(p>2n&&prime(p))hits.push([t,p.toString()]);}if(hits.length)forced.push([j,hits]);}
  const result=[];
  for(let m=first;m<=last;m++)for(let j=0;j<=lastCatalan;j++){
    const n=F[m]+(j===0?0n:C[j]);if(n>=limit)throw Error("search threshold");
    let hits=0,matched=0,same=0,off=0,best=null,offsetIndependent=null;
    for(let s=2;F[s]<n;s++)for(let t=1;F[s]+C[t]+3n<=n;t++){
      const p=n-F[s]-C[t];if(p%2n===0n||!prime(p))continue;
      hits++;if(j===t){matched++;if(s%2===m%2)same++;}else off++;
      if(best===null||p<BigInt(best.p))best={s,t,p:p.toString()};
      if(t!==j&&(offsetIndependent===null||p<BigInt(offsetIndependent.p)))offsetIndependent={s,t,p:p.toString()};
    }
    result.push({m,j,N:n.toString(),count:hits,matched,same,off,w:best,offWitness:offsetIndependent});
  }
  return {forced,result};
}

function countsCsv(data) {
  const keys=["m","j","N","count","matched","same","off","min_prime","min_prime_s","min_prime_t","min_off_prime","min_off_s","min_off_t"];
  const list=[keys.join(",")];
  for(const {m,j,N,count,matched,same,off,w,offWitness:v} of data.result) {
    list.push([m,j,N,count,matched,same,off,w?.p??"",w?.s??"",w?.t??"",v?.p??"",v?.s??"",v?.t??""].join(","));
  }
  return list.join("\n")+"\n";
}

process.stdout.write(countsCsv(structuredFibonacciSearch(68,114,12)));
