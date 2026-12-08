export function scaleFamilies() {
  const qbase=278460;
  const divisors=n=>Array.from({length:Math.floor(Math.sqrt(n))},(_,i)=>i+1).filter(d=>n%d===0).flatMap(d=>d*d===n?[d]:[d,n/d]).sort((a,b)=>a-b);
  const prime=n=>n>1&&divisors(n).length===2;
  const power=(a,n,q)=>{let x=1;while(n){if(n%2)x=x*a%q;a=a*a%q;n=Math.floor(n/2)}return x};
  const result=[];
  for(const m of divisors(qbase)) {
    const q=m-1, scale=m/5;
    if(m%5 || !prime(q))continue;
    const S=divisors(scale),suborders=divisors(q-1);
    const ratios=[];
    for(const a of S)for(const b of S)ratios.push({a,b,v:(q-b%q)*power(a,q-2,q)%q});
    const forbidden=suborders.map(order=>({order,witness:ratios.find(x=>power(x.v,order,q)===1)??null}));
    const eligible=forbidden.filter(x=>!x.witness).map(x=>x.order);
    const maximal=eligible.filter(d=>!eligible.some(e=>d!==e&&e%d===0));
    const allNonidentity=eligible.length===1&&eligible[0]===1;
    result.push({q,scale,scale_divisors:S,unobstructed_maximal_subgroup_orders:maximal,
       intercepted_prime_subgroups:forbidden.filter(x=>prime(x.order)),every_nonidentity_grows:allNonidentity,
       sufficient_nonidentity_factor_count:allNonidentity?Math.floor(q/2)-S.length+1:null});
  }
  return result;
}
export function sortedProfiles(q,scale,mask) {
  const S=Array.from({length:scale},(_,i)=>i+1).filter(v=>scale%v===0);
  const fail=(ds,r)=>{const ss=new Set(ds.flatMap(d=>S.map(a=>a*d%q)));return [...ss].every(d=>!ss.has(q-d)&&!ss.has(q-r*d%q))};
  const levels=[],caps={},counts={},largest=[];
  let max=-1;
  function descend(factors,ds,r,floor) {
    levels[factors.length]=(levels[factors.length]??0)+1;
    if((mask>>BigInt(r)&1n)&&fail(ds,r)) {
      counts[r]=(counts[r]??0)+1;caps[r]=Math.max(caps[r]??0,factors.length);
      if(factors.length>max){largest.length=0;max=factors.length}
      if(factors.length===max)largest.push({row:r,profile:factors});
    }
    for(let a=floor;a<q;a++){
      const next=[...new Set([...ds,...ds.map(d=>a*d%q)])].sort((a,b)=>a-b);
      if(!fail(next,1))continue;
      if(next.length===ds.length)throw Error("nonidentity stabilizer");
      descend([...factors,a],next,r*a%q,a);
    }
  }
  descend([],[1],1,2);
  return {q,scale,mask:String(mask),hereditary_profiles_by_length:levels,exceptional_profiles_per_row:counts,
         exceptional_profile_count:Object.values(counts).reduce((a,b)=>a+b,0),row_caps:caps,largest};
}
if(typeof process!=="undefined"&&import.meta.url.endsWith(process.argv[1])) {
  console.log(JSON.stringify({scale_families:scaleFamilies(),mod29:sortedProfiles(29,6,6588774n),
    mod59:sortedProfiles(59,12,2323434605418366n)},null,2));
}
