function scanConsecutivePrimes(limitIndex,limitValue) {
  const n=1322164, fixedPrime=20868473, span=1<<19, root=Math.floor(Math.sqrt(limitValue));
  const ids=new Uint8Array(root+1), small=[];
  for(let a=3;a<=root;a+=2){if(ids[a])continue;small.push(a);for(let q=a*a;q<=root;q+=2*a)ids[q]=1;}
  let ordinal=0,lastPrime=0,basePrime=0,firstMultiple=null,numberOfMultiples=0;
  let lowMargin={value:Infinity,index:null,prime:null},maxSlope=-Infinity,minSlope=Infinity;
  const sweeps=[16,17,18,19].map(slope=>({slope,above:0,below:0,equal:0,signRuns:[],minAbs:Infinity,firstClosest:null}));
  function record(prime){
    ++ordinal;lastPrime=prime;if(ordinal===n)basePrime=prime;
    const numerator=prime+fixedPrime, denominator=ordinal+n;
    const slope=numerator/denominator;
    maxSlope=Math.max(maxSlope,slope);minSlope=Math.min(minSlope,slope);
    if(numerator%denominator===0){numberOfMultiples++;if(firstMultiple===null)firstMultiple={ordinal,prime,slope:numerator/denominator};}
    const margin=numerator-15*denominator;
    if(margin<lowMargin.value)lowMargin={value:margin,index:ordinal,prime};
    for(const row of sweeps){
      const difference=numerator-row.slope*denominator;
      const sign=difference===0?"equal":difference<0?"below":"above";
      row[sign]++;
      const last=row.signRuns.at(-1);
      if(last && last.sign===sign)last.last=ordinal;
      else row.signRuns.push({sign,first:ordinal,last:ordinal});
      if(Math.abs(difference)<row.minAbs){row.minAbs=Math.abs(difference);row.firstClosest={ordinal,prime,difference};}
    }
  }
  record(2);
  for(let first=3;first<=limitValue&&ordinal<limitIndex;first+=2*span){
    const last=Math.min(limitValue,first+2*(span-1)),size=Math.floor((last-first)/2)+1;
    const composite=new Uint8Array(size);
    for(const p of small){
      if(p*p>last)break;
      let v=Math.max(p*p,Math.ceil(first/p)*p);if(v%2===0)v+=p;
      for(let j=(v-first)/2;j<size;j+=p)composite[j]=1;
    }
    for(let j=0;j<size&&ordinal<limitIndex;j++)if(!composite[j])record(first+2*j);
  }
  if(ordinal!==limitIndex||basePrime!==fixedPrime)throw Error("incomplete sequence or wrong distinguished prime");
  return {indexUpper:limitIndex,valueUpper:limitValue,lastPrime,basePrime,numberOfMultiples,firstMultiple,lowerSlopeMargin:lowMargin,observedRatioRangeApprox:[minSlope,maxSlope],sweeps};
}
console.log(JSON.stringify(scanConsecutivePrimes(40000000,800000000),null,2));
