function exactCollisionCensus(){
  const primes=[2,3,5,7,11,13,17,19];
  const out=[];
  for(const x of [7,11,13,17,19]){
    const full=primes.filter(p=>p<=x);
    const M=full.reduce((a,b)=>a*b,1);
    const sieved=new Uint8Array(M+1);
    for(const p of full)for(let i=0;i<=M;i+=p)sieved[i]=1;
    const early=full.filter(p=>p<x);
    const layers=early.map(u=>{
      const old=full.filter(p=>p<=u);
      const Q=old.reduce((a,b)=>a*b,1);
      return {u,old,Q,later:full.filter(p=>p>u),profile:new Uint8Array(Q)};
    });
    let run=0;
    for(let t=M-1;t>=0;--t){
      run=sieved[t+1]?run+1:0;
      for(const l of layers)if(run>l.profile[t%l.Q])l.profile[t%l.Q]=run;
    }
    out.push({x,M,layers:layers.map(({u,old,Q,later,profile})=>{
      const r=later.length,units=[];
      for(let i=1;i<=Q;++i)if(old.every(p=>i%p))units.push(i);
      const get=i=>units[i%units.length]+Math.floor(i/units.length)*Q;
      let index=0,single=0,nocollision=0,strict=0,firstExtra=null;
      for(let c=0;c<Q;++c){
        while(get(index)<=c)++index;
        const T=get(index+r)-c;
        const cheap=T<=2*later[0];
        let pair=null;
        for(const q of later)for(let i=0;i<=r&&!pair;++i)for(let j=i+1;j<=r;++j)
          if((get(index+j)-get(index+i))%q===0){pair={q,a:get(index+i)-c,b:get(index+j)-c};break;}
        if(profile[c]<T-1||((profile[c]===T-1)!==(pair===null))||(cheap&&pair))throw Error("first collision");
        if(cheap)++single;
        if(pair){++strict;if(!firstExtra)firstExtra={c,T,actual:profile[c],pair};}
        else ++nocollision;
      }
      return {u,Q,r,oldUnits:units.length,oneHitSpan:single,oneHitExact:nocollision,extra:strict,firstExtra};
    })});
  }
  return out;
}

console.log(JSON.stringify(exactCollisionCensus(),null,2));
