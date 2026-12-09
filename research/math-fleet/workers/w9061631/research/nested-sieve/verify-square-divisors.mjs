function squareAudit(bound) {
  function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
  function divisors(n) {
    const list=[];
    for(let k=1;k*k<=n;k++) if(n%k===0) {
      list.push(k);
      if(k*k!==n) list.push(n/k);
    }
    return list.sort((a,b)=>a-b);
  }
  const ds=Array.from({length:bound+1},(_,x)=>x?divisors(x):[]);
  const sq=Array.from({length:bound+1},(_,x)=>x?divisors(x*x):[]);
  let triples=0,pairs=0,squareTests=0,primitive=0,weightedPairs=[0,0],contractions=0;
  const falseUnscaled=[0,0],firstCounter=[null,null],lostUnscaled=[0,0],firstLost=[null,null],hits=[0,0];
  for(let n=1;n<=bound;n++)for(let x=Math.floor(n/5)+1;5*x<=3*n;x++) {
    const f=5*x-n,raw=[false,false],exact=[false,false],loose=[false,false];
    const counts=[0,0],fiberCounts=[0,0]; let ways=0;
    const cp=gcd(n,x)===1;
    triples++;
    if(cp) primitive++;
    for(const a of ds[x])for(const b of ds[x]) {
      pairs++;
      if((a+b)%f===0) {raw[0]=true;counts[0]++;}
      if((a+n*b)%f===0) {raw[1]=true;counts[1]++;}
    }
    for(const D of sq[x]) {
      squareTests++;
      const G=gcd(D,x),c=D/G,A=x/c;
      const H=gcd(A,G);
      if(H!==gcd(D,x*x/D))throw Error("ratio-fiber symmetry");
      for(const t of ds[H]) {
        ways++;const a=A/t,b=G/t;
        if(D*a!==x*b || x%a || x%b)throw Error("invalid contraction");
        if((A+G)%(t*f)===0) fiberCounts[0]++;
        if((A+n*G)%(t*f)===0) fiberCounts[1]++;
      }
      if ((x+n*D)%(f*c)===0 !== ((x/c)*(1+5*D)%f===0)) throw Error("second cleared identity");
      if(x%c) throw Error("least complement does not divide x");
      for(let j=0;j<2;j++) {
        const L=j?n:1;
        if((x+L*D)%(f*c)===0) {
          exact[j]=true;
          const a=x/c,b=G;
          if(x%a||x%b||(a+L*b)%f) throw Error("invalid canonical inverse");
        }
        if((j?1+5*D:x+D)%f===0) loose[j]=true;
      }
    }
    if(ways!==ds[x].length**2)throw Error("incomplete ratio fibers");
    contractions+=ways;
    for(let j=0;j<2;j++) {
      if(fiberCounts[j]!==counts[j])throw Error("weighted multiplicity mismatch");
      weightedPairs[j]+=counts[j];
      if(raw[j]!==exact[j]||(cp&&raw[j]!==loose[j])) throw Error("failed equivalence "+[n,x,j]);
      if(raw[j]) hits[j]++;
      if(raw[j]&&!loose[j]) {
        lostUnscaled[j]++;
        if(!firstLost[j]) firstLost[j]={n,x,f,D:sq[x].find(D=>{const c=D/gcd(D,x);return (x+(j?n:1)*D)%(f*c)===0;})};
      }
      if(loose[j]&&!raw[j]) {
        falseUnscaled[j]++;
        if(!firstCounter[j]) firstCounter[j]={n,x,f,D:sq[x].find(D=>(j?1+5*D:x+D)%f===0)};
      }
    }
  }
  return {bound,admissibleFirstDenominators:triples,orderedDivisorPairs:pairs,squareDivisors:squareTests,
    canonicalContractions:contractions,weightedOrderedPairs:weightedPairs,primitiveFirstDenominators:primitive,branchHits:hits,falsePositivesAfterDroppingScale:falseUnscaled,firstCounterexamples:firstCounter,falseNegativesAfterDroppingScale:lostUnscaled,firstLost};
}
console.log(JSON.stringify(squareAudit(1500),null,2));
