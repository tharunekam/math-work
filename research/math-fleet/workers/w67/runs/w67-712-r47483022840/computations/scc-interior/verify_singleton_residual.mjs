function verifyCountGap() {
  let seed = 8740331, configurations = 0, accepted = 0, forbidden = 0;
  let nearThreshold=0,gapAtLeastFive=0,missingSingletons=0,pairCaps=0;
  const rand = n => { seed=(Math.imul(seed,1664525)+1013904223)>>>0; return seed%n; };
  const D=120;
  for(let k=2;k<=9;k++) for(let rep=0;rep<1800;rep++) {
    const cap=Array(k).fill(D), atoms=[], singleton=Array(k).fill(0);
    for(let i=0;i<k;i++) {
      const w=rep%4===0 ? D-rand(12) : rep%4===1 ? 55+rand(60) : rand(D+1);
      if(w>0) atoms.push({sig:1<<i,w}); singleton[i]=w; cap[i]-=w;
    }
    const seen=new Set(atoms.map(a=>a.sig));
    for(let t=0;t<3*k;t++){
      const a=rand(k), b=rand(k);if(a===b)continue;
      const sig=(1<<a)|(1<<b)|(rep%2===0 ? (1<<rand(k)):0);
      if(seen.has(sig))continue;
      let max=D;for(let i=0;i<k;i++)if(sig&(1<<i))max=Math.min(max,cap[i]);
      const w=rand(max+1);if(!w)continue;seen.add(sig);atoms.push({sig,w});
      for(let i=0;i<k;i++)if(sig&(1<<i))cap[i]-=w;
    }
    const list=atoms.slice();for(let i=list.length-1;i>0;i--){let j=rand(i+1);[list[i],list[j]]=[list[j],list[i]];}
    const ell=Math.min(list.length,rep%3===0?k-1:rand(k)), marked=list.slice(0,ell);
    const total=atoms.reduce((s,z)=>s+z.w,0), g=k*D-total;
    const singleTotal=singleton.reduce((s,v)=>s+v,0), N=total-singleTotal;
    if(N>g||k*D-singleTotal!==g+N)throw Error("signature resource accounting");
    const isMarked=new Set(marked.map(a=>a.sig)), markedSingleton=singleton.map((_,i)=>isMarked.has(1<<i));
    for(const K of [0,D*D/16,D*D/8,D*D/6,D*D/4]) {
      configurations++;let ok=true;
      for(let i=0;i<k;i++)for(let j=0;j<i;j++){
        const x=singleton[i],y=singleton[j];if(x*y<=K)continue;
        const E=marked.reduce((s,t)=>s+(Boolean(t.sig&(1<<i))!==Boolean(t.sig&(1<<j))?t.w:0),0);
        const C=2*D-(markedSingleton[i]?0:x)-(markedSingleton[j]?0:y);if(E>C)throw Error("residual row cap");pairCaps++;if(8*Math.min(x,y)>3*E)ok=false;
      }
      if(!ok){forbidden++;continue;}accepted++;
      if(!singleton.every(x=>x>0))missingSingletons++;
      if(8*(D-g)>3*D&&(D-g)*(D-g)>K)throw Error("one-missing bound");
      const r=k-ell, highMissing=singleton.filter((p,i)=>!markedSingleton[i]&&p*p>K&&8*p>3*g).length;
      if(highMissing>1)throw Error("multiple large unmarked singletons");
      const unmarkedLarge=singleton.filter((p,i)=>!markedSingleton[i] && p*p>K && 7*p>3*D).length;
      if(unmarkedLarge>1 || (r>=2 && 4*g<(r-1)*D))throw Error("residual gap");
      const large=singleton.map((w,i)=>({w,i})).filter(v=>11*v.w>6*D);
      if(large.length>=2 && large.some(v=>!markedSingleton[v.i]))throw Error("marked heavy pair");
      if(r>=2&&4*g<(r-1)*D&&(16+3*(r-1))*g<8*(r-1)*D)throw Error("count-gap bound");
      if(g<3*D/4)nearThreshold++;
      if(r>=5){gapAtLeastFive++;if(g<D)throw Error("five-label gap");}
    }
  }
  return {configurations,accepted,pairCaps,violationsOfPairPremise:forbidden,acceptedWithinThreeQuartersOfCapacity:nearThreshold,
    acceptedWithAtLeastFiveCountGap:gapAtLeastFive,acceptedWithMissingSingletons:missingSingletons};
}
console.log(JSON.stringify(verifyCountGap(),null,2));
