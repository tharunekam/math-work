function replay() {
  const all=[];
  let seeds=0,rawTicks=0,forcedComparisons=0,complementPairs=0;
  const step=(x,bit,mask)=>((x>>>1)^(x|((x<<1)|bit)))&mask;
  function trace(x,h,drive) {
    const mask=2**h-1;
    let out=0;
    for(let t=0;t<h;t++) {
      out+=(x&1)*2**t;
      x=step(x,drive(t),mask);
      rawTicks++;
    }
    return out;
  }
  for(let h=0;h<=14;h++) {
    const n=2**h,mask=n-1,seen=new Uint8Array(n);
    for(let a=0;a<n;a++) {
      let result=0;
      for(let i=0;i<h;i++){
        const prior=a&(2**i-1);
        const code=(Math.imul(prior,0x45d9f3b)^(53*i)^(prior>>>2))>>>0;
        let x=a;
        for(let t=0;t<i;t++){x=step(x,(code>>>(t%13))&1,mask);rawTicks++;}
        result|=(x&1)<<i;
      }
      if(seen[result]++)throw Error("A causal mixed protocol was not injective");
    }
    seeds+=n;
    for(let mode=0;mode<5;mode++) {
      const w=t=>((Math.imul(t+15,0x2ad2347*(mode+1))>>>(t%19))&1);
      let simultaneous=0;
      for(let a=0;a<n;a++){
        const one=trace(a,h,w),two=trace(a,h,t=>1-w(t));
        let ok=true;
        for(let t=0;t<h;t++){
          const color=w(t),next=w(t+1),bit=((color?one:two)>>>t)&1;
          if(bit===(color?next:1-next)){ok=false;break;}
        }
        if(ok)simultaneous++;
      }
      if(simultaneous!==1)throw Error("The complementary drivers did not have a unique initial row");
      complementPairs++;
    }
    all.push({width:h,distinct_mixed_observations:n});
  }
  const periods=[];
  for(const p of [2,3])for(let m=0;m<=Math.floor(20/p);m++){
    const h=m*p,mask=2**h-1,words=2**p-1;
    let successes=0,extra=0,isolated=0;
    for(let a=0;a<=mask;a++){
      let flags=0;
      for(let z=1;z<=words;z++){
        let state=a,hit=false;
        for(let t=0;t<h;t++) {
          const b=(z>>>(t%p))&1,next=(z>>>((t+1)%p))&1;
          forcedComparisons++;
          if(b&&(state&1)===next){hit=true;break;}
          state=step(state,b,mask);
        }
        if(!hit) flags|=1<<(z-1);
      }
      const singles=p===2?3:11;
      const iso=(flags&singles)===0;
      isolated+=+iso;
      successes+=+(flags===0);
      extra+=+(iso&&flags!==0);
    }
    const x=2**m,expected=p===2?(x-1)**2:Math.max(0,(x-1)**3-(3*x-2));
    if(expected!==successes || (x-1)**p!==isolated)throw Error("Closed formula failed");
    periods.push({p,m,h,rows:mask+1,all_drivers:successes,isolated_drivers:isolated,
                  additional_adjacent_exceptions:extra});
  }
  return {causal_protocols:all,causal_seed_windows:seeds,raw_rule30_updates:rawTicks,
          complement_protocol_pairs:complementPairs,forced_comparisons:forcedComparisons,periods};
}
console.log(JSON.stringify(replay(),null,2));
