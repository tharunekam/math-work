function certifyCollisionClasses(candidateRows) {
  const fibPeriod=(m)=>{
    let x=0,y=1;
    for(let k=1;k<=5040;k++){
      const z=(x+y)%m;x=y;y=z;
      if(x===0&&y===1)return k;
    }
    throw Error("period exceeds the certified limit");
  };
  const gcd=(x,y)=>y===0n?x:gcd(y,x%y);
  function prime(n){
    if(n<2)return false;
    for(let i=2;i*i<=n;i++)if(n%i===0)return false;
    return true;
  }
  return candidateRows.map(({parity,chosen})=>{
    let a=0n,m=1n;
    for(const [p,r] of chosen){
      if(!prime(p)||m%BigInt(p)===0n)throw Error("non-squarefree basis");
      while(Number(a%BigInt(p))!==r)a+=m;
      m*=BigInt(p);
    }
    if(Number(a%2n)!==parity || a>=m)throw Error("incorrect CRT");
    const divs=chosen.map(([p])=>BigInt(p));
    const period=Number(chosen.map(([p])=>BigInt(fibPeriod(p))).reduce((x,y)=>x/gcd(x,y)*y,1n));
    const fib=[0n,1n];
    for(let i=2;i<=2*period+10;i++)fib.push((fib[i-1]+fib[i-2])%m);
    if(fib[period]!==0n || fib[period+1]!==1n)throw Error("whole-modulus pair failed");
    let histogram={},minimumDivisors=Infinity,exceptionalPrimeHits=0,classesChecked=0;
    function validate(w) {
      const residual=((a-w)%m+m)%m,g=gcd(residual,m);
      if(g===1n)throw Error("uncovered collision");
      if(divs.some(p=>p!==2n&&p===residual))exceptionalPrimeHits++;
      const divisors=divs.filter(p=>g%p===0n);
      const key=String(divisors.length);
      histogram[key]=(histogram[key]??0)+1;
      minimumDivisors=Math.min(minimumDivisors,divisors.length);
      classesChecked++;
    }
    for(let t=6;t<6+period;t++){
      validate(fib[2*t-1]+fib[t]**2n);
      if(t%3===1)validate(fib[2*t-3]+fib[t]**2n);
    }
    for(const w of [9,14,17,22,30,59])validate(BigInt(w));
    if(exceptionalPrimeHits)throw Error("a divisor could equal a repeated prime");
    const n=Number(a),f=[0,1];while(f.at(-1)<n)f.push(f.at(-1)+f.at(-2));
    const witnesses=[];
    for(let s=2;f[s]<=n-4;s++){
      for(let t=2;f[t]**2<=n-3-f[s];t++){
        if(f[s]%2===0 && f[t]%2===0)continue;
        const p=n-f[s]-f[t]**2;
        if(p%2===1 && prime(p))witnesses.push({p,s,t});
      }
    }
    if(new Set(witnesses.map(w=>w.p)).size!==witnesses.length)throw Error("first member repeats a prime");
    return {parity,modulus:m.toString(),residue:a.toString(),primeCoordinates:chosen,period,classesChecked,factorCountHistogram:histogram,minimumDivisors,exceptionalPrimeHits,firstMemberRepresentationCount:witnesses.length,firstMemberWitnesses:witnesses};
  });
}

function progressionMean(row) {
  const M=BigInt(row.modulus),a=BigInt(row.residue),P=row.period;
  const divisors=row.primeCoordinates.map(([p])=>BigInt(p));
  const f=[0n,1n];for(let i=2;i<P;i++)f.push((f[i-1]+f[i-2])%M);
  const squares=f.map(v=>v*v%M);let h=0;
  for(let s=0;s<P;s++)for(let t=0;t<P;t++){
    if(s%3===0&&t%3===0)continue;
    if(divisors.every(p=>(a-f[s]-squares[t])%p!==0n))h++;
  }
  let tot=M;for(const p of divisors)tot=tot/p*(p-1n);
  const numerator=M*BigInt(h),denominator=2n*tot*BigInt(P*P);
  const coeff=Number(numerator)/Number(denominator)/Math.log((1+Math.sqrt(5))/2)**2;
  return {residue:row.residue,modulus:row.modulus,period:P,admissible:h,phasePairs:P*P,totient:tot.toString(),numerator:numerator.toString(),denominator:denominator.toString(),approximateConditionalCoefficient:coeff};
}

const rows=certifyCollisionClasses([{"chosen":[[2,0],[3,0],[7,1],[5,4],[11,6],[41,2],[31,25],[61,3]],"parity":0},{"chosen":[[2,1],[3,2],[5,3],[11,6],[23,22],[7,3],[31,22],[61,8],[19,11],[17,2]],"parity":1}]);
console.log(JSON.stringify({rows,means:rows.map(progressionMean)},null,2));
