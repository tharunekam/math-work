function validatePrimeBanks() {
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const isPrime=n=>n>=2&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).every(x=>n%x!==0);
  const primes=Array.from({length:4999},(_,i)=>i+2).filter(isPrime);
  const qs=[3,7,11,19,23], D=qs.reduce((a,b)=>a*b,1);
  let units=0,covered=0,integerHits=0,coveredByTemplate=Array(qs.length).fill(0);
  for(let k=0;k<D;k++){
    const p=1+20*k,x=1+4*k;
    const actual=qs.map(q=>((q+1)/4*p*x)%q===0);
    if(actual.some(Boolean))integerHits++;
    if(gcd(p,D)!==1)continue;
    units++;
    if(actual.some(Boolean))covered++;
    for(let j=0;j<qs.length;j++){
      if(actual[j]!==((p+4)%qs[j]===0))throw Error("prime class mismatch");
      if(actual[j])coveredByTemplate[j]++;
    }
  }
  const predicted=qs.reduce((a,b)=>a*(b-2),1);
  if(units-covered!==predicted || units!==qs.reduce((a,b)=>a*(b-1),1))throw Error("CRT census");
  let twoPrimePairs=0,twoTrials=0,providedTwo=0,threeClasses=0,threeIdentities=0;
  const bound=5000;
  for(let m=3;m<=24;m++)for(const p of primes){
    if(m%p===0)continue;
    twoPrimePairs++;
    let hit=false;
    for(let x=Math.floor(p/m)+1;x<=Math.floor(2*p/m);x++){
      twoTrials++;
      const d=m*x-p;
      if((p*x)%d===0){const y=p*x/d;if(y<x||m*x*y!==p*(x+y))throw Error("two");hit=true;}
    }
    if(hit!==((p+1)%m===0))throw Error("two class "+[m,p]);
    if(hit)providedTwo++;
    const f=m-p%m,x=(p+f)/m;
    for(const q of [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]){
      if((q+1)%f!==0||p*x%q!==0)continue;
      threeClasses++;
      const [M,P,X,Q,T]=[m,p,x,q,(q+1)/f].map(BigInt);
      const Y=T*P*X,Z=Y/Q;
      if(Y%Q!==0n || X<=0n ||Y<=0n||Z<=0n||M*X*Y*Z!==P*(X*Y+X*Z+Y*Z))throw Error("three");
      threeIdentities++;
    }
  }
  return {primeBound:bound,numeratorRange:[3,24],twoPrimePairs,twoTrials,providedTwo,threeClasses,threeIdentities,
    periodExample:{m:5,P:20,primes:qs,period:D,integerHits,units,covered,remaining:units-covered,coveredByTemplate,
    proportion:[covered/gcd(covered,units),units/gcd(covered,units)]}};
}
console.log(JSON.stringify(validatePrimeBanks(),null,2));
