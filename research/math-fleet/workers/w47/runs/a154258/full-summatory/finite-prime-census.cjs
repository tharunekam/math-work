function finitePrimeCensus(exponents=[8,16,32,60]){
  const primes=[3,5,7,11,13],progressions=[{q:1,a:0},{q:24,a:6},{q:24,a:7}],results=[];
  function phases(q,a){
    const periodState=[];
    let x=0,y=1%q;
    do {
      periodState.push(x);
      const z=(x+y)%q;x=y;y=z;
    }while(x!==0||y!==1%q||periodState.length%3!==0);
    const P=periodState.length;
    const h=primes.map(p=>{let count=0;for(let s=0;s<P;s++)for(let t=0;t<P;t++){
      if(s%3===0&&t%3===0)continue;
      if((p+periodState[s]+periodState[t]**2)%q===a)count++;
    }return count});
    return {q,a,phasePeriod:P,phaseCounts:h,totalPhases:h.reduce((x,y)=>x+y,0)};
  }
  const coeff=progressions.map(x=>phases(x.q,x.a));
  for(const digits of exponents){
    const X=10n**BigInt(digits),f=[0n,1n];
    while(f.at(-1)<X)f.push(f.at(-1)+f.at(-2));
    const cells=new Map();
    for(let i=0;i<primes.length;i++){
      const p=BigInt(primes[i]),bit=1<<i;
      for(let s=2;f[s]<=X-p-1n;s++){
        for(let t=2;f[t]**2n<=X-p-f[s];t++){
          if(s%3===0&&t%3===0)continue;
          const n=p+f[s]+f[t]**2n,old=cells.get(n)??0;
          cells.set(n,(((old>>5)+1)<<5)|((old&31)|bit));
        }
      }
    }
    const blocks=coeff.map(c=>{
      let triples=0,distinctInputs=0,distinctPrimeIncidences=0,multipleInputs=0,atLeastTwoDifferentPrimes=0;
      for(const [n,tag] of cells){
        if(Number(n%BigInt(c.q))!==c.a)continue;
        const pairs=tag>>5,mask=tag&31,primeCount=primes.reduce((k,_,i)=>k+((mask>>>i)&1),0);
        triples+=pairs;distinctInputs++;distinctPrimeIncidences+=primeCount;
        multipleInputs+=Number(pairs>=2);atLeastTwoDifferentPrimes+=Number(primeCount>=2);
      }
      return {q:c.q,a:c.a,triples,distinctInputs,distinctPrimeIncidences,multipleInputs,atLeastTwoDifferentPrimes};
    });
    let explicit=0;
    for(let t=2;f[t]**2n+6n<=X;t++){
      const n=f[t]**2n+6n;
      if(((cells.get(n)??0)&3)!==3)throw Error("missing explicit 3/5 overlap");
      explicit++;
    }
    results.push({X:X.toString(),explicitThreeFiveInputs:explicit,blocks});
  }
  return {primes,phaseWeights:coeff,results};
}

console.log(JSON.stringify(finitePrimeCensus(),null,2));
