function tripleLift(oldPrimes, added, ranks) {
  if (added.length!==3 || !oldPrimes.includes(2) || !oldPrimes.includes(3))
    throw Error("expected three fresh rows and an old six-wheel");
  const Q=oldPrimes.reduce((n,p)=>n*p,1),phi=oldPrimes.reduce((n,p)=>n*(p-1),1);
  const [q0,q1,q2]=added,phaseCount=q0*q1*q2,maxRank=Math.max(...ranks)+6;
  if(maxRank>21)throw Error("mask width unsupported by this verifier");
  const pop=new Uint8Array(1<<maxRank);
  for(let bit=1;bit<pop.length;bit++)pop[bit]=pop[bit>>1]+(bit&1);
  const inverse=new Int32Array(phaseCount);
  for(let t=0;t<phaseCount;t++) {
    const c=added.map(q=>(q-(t*(Q%q)%q))%q);
    inverse[c[0]+q0*(c[1]+q1*c[2])]=t;
  }
  const ring=new Float64Array(maxRank+1),starts=[];
  let n=0,spanCap=0;
  const peaks=ranks.map(r=>({r,span:0,count:0,first:Infinity}));
  function classes(q,lo,left,right,m) {
    const masks=new Int32Array(q);
    for(let i=1;i<m;i++)masks[ring[(lo+i)%ring.length]%q]|=1<<(i-1);
    const groups=[],empty=[];
    for(let c=0;c<q;c++){
      if(c===left%q||c===right%q)continue;
      const hit=masks[c];
      if(hit)groups.push({mask:hit,choices:[c]});
      else empty.push(c);
    }
    if(empty.length)groups.push({mask:0,choices:empty});
    return groups;
  }
  function accept(value) {
    if(n<maxRank)starts.push(value);
    ring[n%ring.length]=value;
    if(n>=maxRank)spanCap=Math.max(spanCap,value-ring[(n-maxRank)%ring.length]);
    for(const peak of peaks)for(let loss=0;loss<=6;loss++){
      const m=peak.r+loss;
      if(n<m)continue;
      const lo=n-m,left=ring[lo%ring.length],span=value-left;
      if(left>=Q||span<peak.span)continue;
      let capacity=0;
      for(const q of added)capacity+=Math.min(2,Math.ceil(span/(2*q)));
      if(loss>capacity)continue;
      const groups=added.map(q=>classes(q,lo,left,value,m));
      const caps=groups.map(gs=>Math.max(...gs.map(g=>pop[g.mask])));
      if(caps[0]+caps[1]+caps[2]<loss)continue;
      for(const a of groups[0]){
        if(pop[a.mask]+caps[1]+caps[2]<loss||pop[a.mask]>loss)continue;
        for(const b of groups[1]){
          const ab=a.mask|b.mask;
          if(pop[ab]+caps[2]<loss||pop[ab]>loss)continue;
          for(const c of groups[2]){
            if(pop[ab|c.mask]!==loss)continue;
            if(span>peak.span){peak.span=span;peak.count=0;peak.first=Infinity;}
            peak.count+=a.choices.length*b.choices.length*c.choices.length;
            for(const i of a.choices)for(const j of b.choices)for(const k of c.choices)
              peak.first=Math.min(peak.first,left+Q*inverse[i+q0*(j+q1*k)]);
          }
        }
      }
    }
    n++;
  }
  // Build these base wheels by lifting actual residues prime by prime instead
  // of using the segmented integer sieve in the other verifier.
  let units=[0],period=1;
  for(const p of oldPrimes){
    const next=[];
    for(let t=0;t<p;t++)for(const u of units){
      const v=u+t*period;
      if(v%p)next.push(v);
    }
    period*=p;units=next;
  }
  for(const u of units)accept(u);
  if(n!==phi||period!==Q)throw Error("old order mismatch");
  for(let i=0;i<maxRank;i++)accept(starts[i%phi]+(Math.floor(i/phi)+1)*Q);
  if(spanCap>6*Math.min(...added))throw Error("advertised two-hit input is false");
  return {oldPrimes,added,Q,phi,child_modulus:Q*phaseCount,child_totient:phi*added.reduce((n,p)=>n*(p-1),1),
    maximum_old_rank:maxRank,maximum_old_span:spanCap,per_prime_deletion_cap:2,answer:peaks};
}

const small=[2,3,5,7,11,13,17];
const results=[tripleLift(small,[19,23,29],[1,7,8]),tripleLift([...small,19],[23,29,31],[1,8,9,10])];
process.stdout.write(JSON.stringify(results,null,2)+"\n");
