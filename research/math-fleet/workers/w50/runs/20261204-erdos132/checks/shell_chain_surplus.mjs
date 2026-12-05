function auditChainSurplus() {
  const N=6, M=1<<N;
  const points=Array.from({length:M},(_,i)=>Array.from({length:N},(_,j)=>j).filter(j=>(i>>j)&1));
  const pop=x=>points[x].length;
  const blocks=Array.from({length:M},()=>Array(M).fill(0));
  for(let i=0;i<M;++i) for(let j=0;j<M;++j){
    let angles=0;
    for(const a of points[i]) for(const b of points[j]){
      angles|=1<<((a-b+N)%N);
      angles|=1<<((b-a+N)%N);
    }
    blocks[i][j]=pop(angles);
  }
  const lt=(a,b)=>a%b===0||b%a===0;
  function maximumChain(ns){
    let best=0;
    for(let mask=0;mask<(1<<ns.length);++mask){
      const s=ns.filter((_,k)=>(mask>>k)&1);
      if(s.every(x=>s.every(y=>lt(x,y)))) best=Math.max(best,s.length);
    }
    return best;
  }
  const cache=new Map();
  const out={root_order:N,radii:3,subsets:0,raw_edges:0,
    incomparable_occupancy_profiles:0,strict_gains_over_shell_sum:0,
    chain_cover_bound_attained:0,worst_surplus_over_lower:0};
  for(let a=0;a<M;++a) for(let b=0;b<M;++b) for(let c=0;c<M;++c){
    const rows=[a,b,c].filter(v=>v!==0), ns=rows.map(pop);
    const ck=ns.join(',');
    let deficit=cache.get(ck);
    if(deficit===undefined){deficit=rows.length-maximumChain(ns);cache.set(ck,deficit);}
    let baseline=0,actual=0;
    for(let i=0;i<rows.length;++i)for(let j=i;j<rows.length;++j){
      baseline+=Math.max(ns[i],ns[j]);
      actual+=blocks[rows[i]][rows[j]];
    }
    if(actual<baseline+deficit) throw Error('chain surplus failure');
    ++out.subsets;
    out.raw_edges+=(pop(a)+pop(b)+pop(c))**2;
    if(deficit>0) ++out.incomparable_occupancy_profiles;
    if(actual>baseline) ++out.strict_gains_over_shell_sum;
    if(actual===baseline+deficit) ++out.chain_cover_bound_attained;
    out.worst_surplus_over_lower=Math.max(out.worst_surplus_over_lower,actual-baseline-deficit);
  }
  return out;
}
console.log(JSON.stringify(auditChainSurplus(), null, 2));
