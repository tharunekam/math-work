function replay(maxN=5) {
  let graphs=0,cases=0,assertions=0,tupleDistributions=0,nonemptyWitnesses=0;
  const assert=(x)=>{assertions++;if(!x)throw Error("finite DRC replay failed")};
  for(let n=1;n<=maxN;n++){
    const m=1<<n, all=m-1, pop=Array.from({length:m},(_,i)=>i.toString(2).replace(/0/g,"").length);
    const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    const groups=Array.from({length:n+1},(_,k)=>Array.from({length:m},(_,i)=>i).filter(i=>pop[i]===k));
    for(let code=0;code<(1<<edges.length);code++){
      graphs++;
      const blue=Array(n).fill(0);
      edges.forEach(([i,j],a)=>{if((code>>a)&1){blue[i]|=1<<j;blue[j]|=1<<i}});
      const common=Array(m).fill(all);
      for(let s=1;s<m;s++){const b=s&-s;common[s]=common[s^b]&blue[31-Math.clz32(b)]}
      const bmin=Math.min(...blue.map(s=>pop[s]));
      let dist=Array(m).fill(0);dist[all]=1;
      for(let t=1;t<=3;t++){
        const next=Array(m).fill(0);
        for(let s=0;s<m;s++)for(const b of blue)next[s&b]+=dist[s];
        dist=next;tupleDistributions++;
        const total=n**t;
        assert(dist.reduce((a,b)=>a+b,0)===total);
        const sumSize=dist.reduce((a,b,s)=>a+b*pop[s],0);
        assert(sumSize===blue.reduce((a,b)=>a+pop[b]**t,0));
        assert(sumSize>=n*bmin**t);
        for(let k=1;k<=n;k++)for(let H=1;H<=n;H++){
          cases++;
          const bad=groups[k].filter(q=>pop[common[q]]<H);
          let sumBad=0,best=-Infinity,bestMask=0;
          for(let s=0;s<m;s++)if(dist[s]){
            const count=bad.filter(q=>(q&s)===q).length;
            sumBad+=dist[s]*count;
            if(pop[s]-count>best){best=pop[s]-count;bestMask=s}
          }
          assert(sumBad===bad.reduce((a,q)=>a+pop[common[q]]**t,0));
          assert(sumBad<=groups[k].length*(H-1)**t);
          assert(total*best>=sumSize-sumBad);
          assert(total*best>=n*bmin**t-groups[k].length*(H-1)**t);
          let survivor=bestMask;
          for(const q of bad)if((q&survivor)===q)survivor&=~(q&-q);
          assert((survivor&bestMask)===survivor);
          assert(pop[survivor]>=best);
          assert(groups[k].every(q=>(q&survivor)!==q||pop[common[q]]>=H));
          if(pop[survivor]>=k)nonemptyWitnesses++;
        }
      }
    }
  }
  return {maxN,graphs,cases,tupleDistributions,nonemptyWitnesses,assertions,failed:0,scope:"exact finite integer dependent-random-choice identities and witness deletion; not the asymptotic theorem"};
}
console.log(JSON.stringify(replay(),null,2));
