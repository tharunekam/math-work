function selection() {
  const band=[2250000000000000,2750000000000000], primes=[2,3,7,17,19,23];
  const base=primes.reduce((a,b)=>a*b,1),factor=5*11,mod=base*factor;
  const fs=[],cs=[],top=BigInt(band[1]);
  for(let a=1n,b=2n;a<=top;[a,b]=[b,a+b])fs.push(Number(a));
  for(let t=1n,c=1n;c<=top;c=c*2n*(2n*t+1n)/(t+2n),t++)cs.push(Number(c));
  const all=[...new Set(fs.flatMap(f=>cs.map(c=>f+c)).filter(x=>x+3<=band[1]))].sort((a,b)=>a-b);
  const boundaries=all.map(x=>x+3).filter(x=>x>=band[0]);
  if(boundaries.length<2)throw Error('two activation boundaries needed');
  const gaps=boundaries.slice(1).map((right,i)=>({left:boundaries[i],right,width:right-boundaries[i]})).sort((a,b)=>b.width-a.width||a.left-b.left);
  const gap=gaps[0],lo=gap.left+64,hi=gap.right-64,xs=all.filter(x=>x<=lo-3);
  if(all.filter(x=>x<=hi-3).length!==xs.length||lo-xs.at(-1)<=23)throw Error('eligibility');
  const counts=new Int16Array(base);
  for(let mask=0;mask<(1<<primes.length);mask++){
    let divisor=1,sign=1;for(let i=0;i<primes.length;i++)if(mask&(1<<i)){divisor*=primes[i];sign=-sign}
    const h=new Int16Array(divisor);for(const x of xs)h[x%divisor]++;
    for(let r=0;r<base;r++)counts[r]+=sign*h[r%divisor];
  }
  const phaseHistogram={};for(const v of counts)phaseHistogram[v]=(phaseHistogram[v]||0)+1;
  const ranked=Array.from({length:base},(_,r)=>r).sort((a,b)=>counts[a]-counts[b]||a-b);
  // Include every tie at the 48th rank, then keep one best 5/11 lift per independent base.
  const cutoff=counts[ranked[47]],bases=ranked.filter(r=>counts[r]<=cutoff);
  function gcd(a,b){while(b){const t=a%b;a=b;b=t}return a}
  const lifted=bases.map(r=>{
    const surviving=xs.filter(x=>gcd((r-x%base+base)%base,base)===1);
    if(surviving.length!==counts[r])throw Error('base projection mismatch');
    let best=null;
    for(let k=0;k<factor;k++){const R=r+base*k;const s=surviving.reduce((a,x)=>a+Number(R%5!==x%5&&R%11!==x%11),0);
      if(best===null||s<best.survivors)best={baseResidue:r,baseSurvivors:counts[r],residue:R,survivors:s};}
    return best;
  }).sort((a,b)=>a.survivors-b.survivors||a.baseSurvivors-b.baseSurvivors||a.residue-b.residue);
  const phases=lifted.slice(0,4).map(w=>{let first=lo+(w.residue-lo%mod+mod)%mod;let members=1+Math.floor((hi-first)/mod);return {...w,first,last:first+(members-1)*mod,members}});
  return {band,activationBoundaries:boundaries,gap,searchBounds:[lo,hi],distinctEligibleShifts:xs.length,base,basePrimes:primes,baseHistogram:phaseHistogram,baseTiesAt48:cutoff,basePhasesLifted:bases.length,liftPrimes:[5,11],modulus:mod,lifted,phases,total:phases.reduce((n,x)=>n+x.members,0)};
}

console.log(JSON.stringify(selection(), null, 2));
