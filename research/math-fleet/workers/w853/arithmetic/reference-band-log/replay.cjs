// Exact prime valuations independently compare the row score and band score.
"use strict";
function* permutations(a, start=0) {
  if (start===a.length) { yield a.slice(); return; }
  for (let j=start;j<a.length;j++) {
    [a[start],a[j]]=[a[j],a[start]];
    yield* permutations(a,start+1);
    [a[start],a[j]]=[a[j],a[start]];
  }
}
function valuation(m,p) {
  let k=0n;
  while (m%p===0n) { m/=p; k++; }
  return k;
}
function verify() {
  let profiles=0, weightedTerms=0, coordinates=0;
  for(let n=0;n<=8;n++) {
    const bands=Array.from({length:n},(_,i)=>i), ds=[...permutations(bands.slice())].filter(s=>s.every((k,i)=>k!==i));
    const profilesAtN=Array.from({length:Math.max(1,n-1)},(_,r)=>bands.map(k=>k?1+(k-1+r)%(n-1):0));
    for(const b of profilesAtN) for(const t of profilesAtN) {
      profiles++;
      const mass=bands.map(()=>0n),left=[0n,0n,0n,0n],ps=[2n,3n,5n,7n];
      for(const perm of ds) {
        weightedTerms++;
        const gaps=perm.map((j,i)=>Math.abs(i-j));
        const ref=gaps.reduce((w,k)=>w*BigInt(b[k]),1n);
        const target=gaps.reduce((w,k)=>w*BigInt(t[k]),1n);
        for(const k of gaps) mass[k]+=ref;
        ps.forEach((p,i)=>{left[i]+=ref*(valuation(target,p)-valuation(ref,p));});
      }
      ps.forEach((p,i)=>{
        let right=0n;
        for(let k=1;k<n;k++) right+=mass[k]*(valuation(BigInt(t[k]),p)-valuation(BigInt(b[k]),p));
        if(right!==left[i]) throw Error("distinct exponent at "+[n,p,b,t]);
        coordinates++;
      });
    }
  }
  return {orders:[0,8],profiles,weightedTerms,coordinates};
}
if(require.main===module) console.log(JSON.stringify(verify()));
module.exports={verify};
