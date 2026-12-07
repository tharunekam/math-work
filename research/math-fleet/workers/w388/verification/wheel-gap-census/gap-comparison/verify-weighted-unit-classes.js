function verify() {
  const levels=[[3,5],[5,7],[7,11],[11,13],[3,5,7],[5,7,11],[7,11,13]];
  let state=223092870;
  function rng(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state;}
  const results=[];
  for(const ps of levels) {
    const M=ps.reduce((a,p)=>a*p,1);
    const units=Array.from({length:M},(_,i)=>i).filter(i=>ps.every(p=>i%p));
    let tests=0,sets=0;
    for(let trial=0;trial<64;trial++) {
      const weights=new Uint8Array(M); for(const u of units) weights[u]=rng()%10;
      const good=units.filter(()=>rng()%100<15+trial);
      if(!good.length)continue;
      let num=1n,den=1n,l=0;
      while(l<ps.length && BigInt(good.length)*den<BigInt(units.length)*num) {
        num*=2n; den*=BigInt(ps[l++]-1);
      }
      if(BigInt(good.length)*den<BigInt(units.length)*num)continue;
      const rep=new Uint8Array(M);
      for(const a of units)for(const b of good){const r=(a-b+M)%M;rep[r]=Math.max(rep[r],weights[a]);}
      let layered=0,total=0;
      for(let t=1;t<=9;t++) {
        const U=units.filter(a=>weights[a]>=t), S=new Set();
        for(const a of U)for(const b of good)S.add((a-b+M)%M);
        if(S.size!==rep.filter(m=>m>=t).length)throw Error('layer discrepancy');
        layered+=S.size; total+=U.length;sets++;
      }
      if(layered!==rep.reduce((a,r)=>a+r,0))throw Error('max sum');
      let a=BigInt(M),b=BigInt(units.length);
      for(const p of ps.slice(0,l)){a*=BigInt(p-1);b*=BigInt(p);}
      if(BigInt(layered)*b<BigInt(total)*a)throw Error('finite density lower bound');
      tests++;
    }
    results.push({primes:ps,M,weightedTests:tests,levelSets:sets});
  }
  return results;
}
console.log(JSON.stringify(verify(),null,2));
