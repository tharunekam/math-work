const D = 278460;
const modulusMasks = [[11,"1594"],[19,"7558"],[23,"4178"],[29,"6588774"],[31,"1916651182"],[37,"12048781294"],[41,"1867241186814"],[43,"340798646"],[47,"18835637523434"],[53,"1235138021096878"],[59,"2323434605418366"],[61,"2273613226524528638"],[67,"3660145826484698782"],[71,"1904538357533391683582"],[73,"801827491959699061758"],[79,"90262783041439694060286"],[83,"1257535800131598351022014"],[89,"46407209737292398989844478"],[97,"13273208295288282532824480766"],[101,"2182831581441917915888233737982"],[103,"216860567636961622674791858174"],[107,"1534246092520493449164376367102"],[109,"131160268505048864256579317530622"],[113,"2086600993532990144149029168045694"],[127,"4624538610445492180189527913733283838"]].map(([m,mask])=>[BigInt(m),BigInt(mask)]);

function divisorsByPairs(n) {
  const out=[];
  for(let d=1;d*d<=n;++d) {
    if(n%d!==0) continue;
    out.push(d);
    if(d*d!==n) out.push(n/d);
  }
  return out.sort((a,b)=>a-b);
}

function trialPrime(n) {
  if(n<2) return false;
  for(let d=2;d*d<=n;++d) if(n%d===0) return false;
  return true;
}

function classifyByHyperbola() {
  const all=new Set(), perScale=[];
  let probes=0, totals=0;
  for(const scale of divisorsByPairs(D).filter(x=>x%5===0)) {
    const C=(D+scale)/5, weight=1+D/scale;
    const divs=divisorsByPairs(C);
    const endpoints=[...new Set(divs.flatMap(d=>[d,scale*d]))];
    const numerators=new Set();
    for(const a of endpoints) for(const b of endpoints) {
      numerators.add(a+b);
      numerators.add(a+weight*b);
    }
    const found=new Set();
    for(const z of numerators) {
      const root=Math.floor(Math.sqrt(z));
      // Either the modulus or the complementary divisor is at most sqrt(z).
      for(let m=scale-1;m<=root;m+=scale) {
        ++probes;
        if(z%m===0 && (m+1)/scale>=2) found.add((m+1)/scale);
      }
      let start=(scale-z%scale)%scale;
      if(start===0) start=scale;
      for(let e=start;e<=root;e+=scale) {
        ++probes;
        if(z%e!==0) continue;
        const m=z/e;
        if((m+1)%scale===0 && (m+1)/scale>=2) found.add((m+1)/scale);
      }
    }
    totals+=numerators.size;
    for(const k of found) all.add(k);
    perScale.push({scale,numerators:numerators.size,indices:found.size});
  }
  const indices=[...all].sort((a,b)=>a-b);
  const primes=indices.filter(trialPrime);
  const failures=indices.map(k=>{
    const p=BigInt(D)*BigInt(k)+1n;
    const first=modulusMasks.find(([m,bits])=>!((bits>>(p%m))&1n));
    return first?Number(first[0]):0;
  });
  return {per_scale:perScale,expanded_per_scale_numerators:totals,divisor_candidates_tested:probes,
    endpoint_indices:indices,prime_indices:primes,first_failed_mask:failures,
    indices_passing_masks:indices.filter((_,i)=>failures[i]===0)};
}

console.log(JSON.stringify(classifyByHyperbola(),null,2));
