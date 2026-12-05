// Exact BigInt regression tests for RankLossPrefixGraft.md; node verify_rank_loss_graft.mjs
function verifyRankLossGraft(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const sums=A=>{const S=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){const x=A[i]+A[j]+A[k];if(S.has(x))return null;S.add(x)}return S};
  const isB3=A=>sums(A)!==null;
  let rng=938717;const rand=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%n};
  function greedy(n){const A=[0n];while(A.length<n){let x=A[A.length-1]+BigInt(1+rand(13));while(!isB3([...A,x]))x++;A.push(x)}return A}
  const pairs=A=>A.flatMap((a,i)=>A.slice(i).map(b=>a+b));
  const floor=(x,d)=>x>=0n?x/d:-((-x+d-1n)/d);
  const mod=(x,q)=>((x%q)+q)%q;
  const config=m=>{const R=2*m*m,q=BigInt(m+1),L=BigInt(6*R+1),Q=q*L,B=m*(m+1)/2,K=B*(B-1)+3*m*B;return {R,q,L,Q,K}};
  let cases=0,deleted=0,nonzero=0,maxOffset=0,trialChecks=0,tailPoints=0,lowRecords=0,positiveDeletionCases=0,largeDiameterCases=0,planted4Cases=0;
  function test(P,T,tag){
    assert(isB3(P)&&isB3(T),"inputs not B3");
    const m=P.length,{R,q,L,Q,K}=config(m),M=P[P.length-1],oldPairs=pairs(P);
    let t=0n;while(P.some(p=>mod(p,q)===t))t++;
    const C=3n*M+1n+mod(t-(3n*M+1n),q);
    assert(C>3n*M&&C<=3n*M+q,"C");
    const oneOne=new Map(),twoOne=new Map();
    function record(map,z,idx){
      assert(!map.has(z),"low signed record not unique");
      map.set(z,idx);lowRecords++;
    }
    for(let i=0;i<T.length;i++)for(let j=0;j<T.length;j++)if(i!==j)record(oneOne,T[i]-T[j],[i,j]);
    for(let i=0;i<T.length;i++)for(let j=i;j<T.length;j++)for(let k=0;k<T.length;k++)if(k!==i&&k!==j)record(twoOne,T[i]+T[j]-T[k],[i,j,k]);
    const bad=new Set(),E=3n*q*BigInt(R);
    function remove(center,map){
      const lo=-floor(-(center-E),Q),hi=floor(center+E,Q);
      assert(hi-lo<=0n,"more than one integer target");
      if(lo===hi)for(const j of map.get(lo)||[])bad.add(j);
    }
    for(let i=0;i<oldPairs.length;i++)for(let j=i+1;j<oldPairs.length;j++)remove(oldPairs[j]-oldPairs[i],oneOne);
    for(const p of P)for(const s of oldPairs)remove(s-p-C,twoOne);
    assert(bad.size<=K,"deletion bound");
    const out=P.slice();let added=0;
    for(let j=0;j<T.length;j++){
      if(bad.has(j))continue;
      let found=false;
      for(let r=0;r<=R;r++){
        const x=C+Q*T[j]+q*BigInt(r);trialChecks++;
        if(isB3([...out,x])){
          assert(x>out[out.length-1],"monotonic");
          assert(j+1<=added+1+K,"rank shift");
          out.push(x);added++;nonzero+=Number(r>0);maxOffset=Math.max(maxOffset,r);found=true;break
        }
      }
      assert(found,"no valid offset");
    }
    assert(isB3(out)&&added===T.length-bad.size,"final check");
    cases++;deleted+=bad.size;tailPoints+=added;positiveDeletionCases+=Number(bad.size>0);largeDiameterCases+=Number(M>10n**15n);planted4Cases+=Number(tag==="planted4");
  }
  for(let i=0;i<80;i++){
    const m=1+rand(7),n=8+rand(10),T=greedy(n),P=greedy(m),{Q}=config(m);
    test(P,T,"plain");
    test(P.map(x=>x*Q),T,"scaled");
    if(m<=n)test(T.slice(0,m).map(x=>x*Q),T,"planted low");
    if(i%4===0)test(P.map(x=>x*10n**30n),T,"huge");
  }
  for(let i=0;i<24;i++){
    const T=greedy(10+rand(8)),{Q}=config(2);
    let z=T[4]+T[5]-T[0]-T[1];
    assert(z>0n,"positive planted shift");
    test([0n,Q*z],T,"planted4");
  }
  return {cases,deleted,positiveDeletionCases,tailPoints,nonzero,maxOffset,trialChecks,lowRecords,largeDiameterCases,planted4Cases};
}
console.log(JSON.stringify(verifyRankLossGraft(), null, 2));
