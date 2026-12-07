// Enumerate the exact one-row transfer for the probability of a single labelled final subset.
// All denominators in the first census are counted as integer residue assignments.
// The three longer windows report floating point errors, explicitly outside the integer census.
function primesThrough(m) {
  const sieve=new Uint8Array(m+1), primes=[];
  for(let i=2;i<=m;i++){if(sieve[i])continue; primes.push(i);if(i*i<=m)for(let j=i*i;j<=m;j+=i)sieve[j]=1}
  return primes;
}
function fixedSubsetCounts(n, rows) {
  let prev=Array(n+1).fill(0n);prev[n]=1n;
  for(const d of rows){const next=prev.map((v,s)=>BigInt(d-s)*v+(s<n?BigInt(n-s)*prev[s+1]:0n));prev=next}
  return prev;
}
function verifySmall() {
  let choices=0, identities=0;
  for(let L=5;L<=25;L+=2)for(let k=0;k<=3;k++)for(let n=0;n<=Math.min(9,L-k);n++){
    const rows=primesThrough(3*L+10).filter(p=>p>L).map(p=>p-k);
    const actual=fixedSubsetCounts(n,rows);
    let total=0n,choose=1n;
    for(let s=0;s<=n;s++){
      const conditioned=fixedSubsetCounts(n-s,rows.map(d=>d-s))[0];
      if(actual[s]!==conditioned)throw Error('specified subset vs protection');
      total+=choose*actual[s];if(s<n)choose=choose*BigInt(n-s)/BigInt(s+1);
      identities++;
    }
    if(total!==rows.reduce((z,d)=>z*BigInt(d),1n))throw Error('sum over all assignments');
    choices++;identities++;
  }
  return {choices,integer_identities:identities};
}
function actualWindow(L) {
  const marks=[0,L], primes=primesThrough(L*L);
  const good=new Uint8Array(L+1);good.fill(1);
  let seed=20261207;
  for(const p of primes){if(p>L)break;
    const permitted=[];for(let a=0;a<p;a++)if(marks.every(u=>u%p!==a))permitted.push(a);
    seed=(1664525*seed+1013904223)>>>0;const a=permitted[seed%permitted.length];
    for(let j=a;j<=L;j+=p)good[j]=0;
  }
  const n=good.reduce((a,b)=>a+b,0)-marks.length;
  let probs=Array(n+1).fill(0);probs[n]=1;let logA=0,T=0;
  for(const p of primes){if(p<=L)continue;const d=p-marks.length;logA+=Math.log1p(-1/d);T+=1/((d-1)*(d-1));
    for(let s=0;s<=n;s++)probs[s]=(1-s/d)*probs[s]+(s<n?(n-s)/d*probs[s+1]:0);
  }
  const A=Math.exp(logA);
  const errors=probs.map((v,s)=>Math.log(v)-s*logA-(n-s)*Math.log1p(-A)+T*(s-n*A)**2/(2*(1-A)**2));
  return {L,x:L*L,protected:marks,unmarked_old_survivors:n,A,T,
    maximum_absolute_log_residual:Math.max(...errors.map(e=>Math.abs(e))),
    empty_subset_log_residual:errors[0],full_subset_log_residual:errors[n]};
}
const result={integer:verifySmall(),floating_point_examples:[100,400,900].map(actualWindow)};
console.log(JSON.stringify(result,null,2));
