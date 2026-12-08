function verify(lossLimit = 420) {
  const primes=[];
  for (let p=2;primes.length<=lossLimit;p++){
    if (primes.every(q=>q*q>p || p%q!==0)) primes.push(p);
  }
  const prefix=[0];
  for(let b=1;b<=lossLimit;b++)prefix.push(prefix[b-1]+primes[b]);
  let tested=0, deficientPrimeCases=0, deficientMemberships=0, maxDeficit=0;
  let weightsChecked=0, nontrivialPrimeWindows=0, maximalRatio=null;
  for(let x=0;x<=lossLimit;x++){
    const actual=new Set();
    for(let b=0;b<x;b++)for(let a=0;a<b;a++)if(prefix[b]-prefix[a]<x)actual.add(a+","+b);
    // Every x tests every possible common cap up to its maximum positive budget.
    for(let L=0;L<=Math.max(1,Math.floor(Math.max(0,x-1)/2));L++){
      const selected=primes.map((p,e)=>({p,e,k:Math.floor(Math.max(0,x-1)/p)})).filter(v=>v.p<=x&&v.k<=L);
      const bad=selected.filter(v=>v.e<L),good=selected.filter(v=>v.e>=L);
      const badMass=bad.reduce((a,v)=>a+v.k,0),mass=selected.reduce((a,v)=>a+v.k,0);
      if(bad.length>L||badMass>L*L||mass>actual.size+L*L)throw new Error("Loss bound at "+[x,L]);
      if(good.length&&badMass>0)nontrivialPrimeWindows++;
      if(badMass>0)deficientPrimeCases++;
      deficientMemberships+=bad.length;
      const fit=good.reduce((a,v)=>a+v.k,0);
      for(const {p,e,k} of good)for(let j=1;j<=k;j++){
        weightsChecked++;
        if(!actual.has((e-j)+","+e)||prefix[e]-prefix[e-j]>j*p)throw new Error("Retained endpoint lost");
      }
      if(fit+badMass!==mass)throw new Error("Partition mismatch");
      if(badMass>maxDeficit)maxDeficit=badMass;
      if(L && (!maximalRatio||badMass*maximalRatio.den>maximalRatio.num*L*L))maximalRatio={num:badMass,den:L*L,x,L};
      tested++;
    }
  }
  return {limit:lossLimit,pairsOfXAndL:tested,checksWithPositiveDiscardedMass:deficientPrimeCases,
          totalDiscardedPrimeMemberships:deficientMemberships,nontrivialPrimeWindows,retainedBlockWeightsChecked:weightsChecked,
          maximumDiscardedMass:maxDeficit,largestDiscardedFractionOfBudget:maximalRatio};
}
function verifyPowerBudget(){
  let xCases=0, exactFloorChecks=0;
  for(const n of [...Array.from({length:151},(_,i)=>BigInt(100+i)),2n**100n,2n**100n+1n,2n**256n]){
    const upper=n**99n,L=n**49n;
    for(const x of [n**100n,n**100n+1n,(n+1n)**100n-1n]){
      if(50n*(upper+L*L)>x)throw Error("Finset-card and squared-loss cost");
      xCases++;
      if(n>=2n**100n)for(const p of [n**52n+1n,n**52n+n,n**99n]){
        if((x-1n)/p>L||p>=x)throw Error("Power cutoff or floor bound");
        exactFloorChecks++;
      }
    }
  }
  return {xCases,exactFloorChecks};
}

console.log(JSON.stringify({injection:verify(),powers:verifyPowerBudget()},null,2));
