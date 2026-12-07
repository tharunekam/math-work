function distanceCensus(){
  const primes=[2,3,5,7,11,13,17,19], cases=[];
  for(const x of [7,11,13,17,19]){
    const all=primes.filter(p=>p<=x),mod=all.reduce((a,b)=>a*b,1);
    const hit=new Uint8Array(mod+1);
    for(const p of all)for(let j=0;j<=mod;j+=p)hit[j]=1;
    let gap=0,Y=0;
    const rows=[...all.slice(0,-1)].map(u=>{
      const factors=all.filter(p=>p<=u),Q=factors.reduce((a,b)=>a*b,1);
      return{u,Q,factors,best:new Uint8Array(Q)};
    });
    for(let c=mod-1;c>=0;--c) {
      gap=hit[c+1]?gap+1:0;
      if(gap>Y)Y=gap;
      for(const l of rows)if(gap>l.best[c%l.Q])l.best[c%l.Q]=gap;
    }
    const layers=rows.map(({u,Q,factors,best})=>{
      const targets=[...new Set([Y,Math.max(1,Y-2)])];
      return{u,Q,targets:targets.map(H=>{
        const starts=[],dist=new Uint8Array(Q);
        for(let c=0;c<Q;++c)if(best[c]>=H)starts.push(c);else dist[c]=255;
        for(const p of factors){
          const step=Q/p;
          for(let k=0;k<step;++k){
            let m=255;
            for(let j=k;j<Q;j+=step)m=Math.min(m,dist[j]);
            for(let j=k;j<Q;j+=step)dist[j]=Math.min(dist[j],m+1);
          }
        }
        const hist={},directAll=starts.length*Q<=10000000;
        const stride=directAll?1:Math.ceil(Q/4096);
        let maxDist=0;
        for(let c=0;c<Q;++c){
          hist[dist[c]]=(hist[dist[c]]||0)+1;maxDist=Math.max(maxDist,dist[c]);
          if(c%stride===0) {
            let direct=255;
            for(const z of starts) {
              let d=0;
              for(const p of factors)if((z-c)%p!==0)++d;
              direct=Math.min(direct,d);
            }
            if(direct!==dist[c])throw Error("incorrect product distance");
          }
        }
        return{H,optimizingPhases:starts.length,maxDistance:maxDist,histogram:hist,independentStride:stride};
      })};
    });
    cases.push({x,mod,Y,layers});
  }
  return cases;
}

console.log(JSON.stringify(distanceCensus(),null,2));
