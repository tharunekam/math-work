// Run with node count-wheel-primes.mjs. Output contains every exceptional odd prime,
// both conditional frequencies for its best assigned residue, the top values,
// and the sums as reduced rational numbers. No external libraries are required.
function boundWheel() {
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function rationalSum(pairs){let numerator=0n,denominator=1n;
  for(const [n,d]of pairs){numerator=numerator*BigInt(d)+BigInt(n)*denominator;denominator*=BigInt(d);
   const g=gcd(numerator,denominator);numerator/=g;denominator/=g;}
  return [String(numerator),String(denominator)];
 }
 const limit=120, primeStrings=new Set();let a=0n,b=1n;
 for(let d=1;d<=limit;d++){[a,b]=[b,a+b];let value=gcd(a,b-1n);
  for(let factor=2n;factor*factor<=value;factor=factor===2n?3n:factor+2n){
   if(value%factor!==0n)continue;
   while(value%factor===0n)value/=factor;
   primeStrings.add(String(factor));
  }
  if(value>1n)primeStrings.add(String(value));
 }
 primeStrings.delete("2");
 const primes=Array.from(primeStrings,BigInt).sort((x,y)=>x<y?-1:1),records=[];
 for(const p of primes){let u=0n,v=1n;const fs=[];
  do{fs.push(u);[u,v]=[v,(u+v)%p];}while(u!==0n||v!==1n);
  const period=fs.length;if(period>limit)throw Error("Invalid small period");
  const periodWithParity=period%3===0?period:period*3;
  const freq=[new Map(),new Map()],total=[0,0];
  for(let s=0;s<periodWithParity;s++){
   const i=Number(s%3!==0),value=fs[s%period];total[i]++;
   freq[i].set(value,(freq[i].get(value)||0)+1);
  }
  records.push({p:String(p),period,evenF:[Math.max(...freq[0].values()),total[0]],oddF:[Math.max(...freq[1].values()),total[1]]});
 }
 const branches=[];
 for(const [targetParity,key,count,tailNumerator] of [["odd","evenF",13,12],["even","oddF",17,6]]){
  const ranked=records.map(row=>({p:row.p,period:row.period,fraction:row[key]}))
    .sort((u,v)=>v.fraction[0]*u.fraction[1]-u.fraction[0]*v.fraction[1]||(BigInt(u.p)<BigInt(v.p)?-1:1));
  const leaders=ranked.slice(0,count),cut=leaders[leaders.length-1].fraction;
  if(cut[0]*(limit+1)<=tailNumerator*cut[1])throw Error("Unenumerated primes could enter");
  const sum=rationalSum(leaders.map(x=>x.fraction));
  if(BigInt(sum[0])>=3n*BigInt(sum[1]))throw Error("No obstruction");
  branches.push({targetParity,branch:key,topCount:count,top:leaders,topSum:sum,tailBound:[tailNumerator,limit+1],minimumOddPrimeDivisors:count+1});
 }
 return {maxPisanoPeriodEnumerated:limit,eligibleExceptionalOddPrimeCount:records.length,exceptionalOddPrimes:records,branches};
}
process.stdout.write(JSON.stringify(boundWheel(),null,2)+"\n");
