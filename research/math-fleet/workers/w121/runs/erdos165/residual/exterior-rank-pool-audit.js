function audit() {
  const pc = x => { let r=0; while(x){x&=x-1;r++} return r; };
  function* subs(x){let y=x;while(true){yield y;if(!y)break;y=(y-1)&x}}
  function graph(n,edges){let A=Array(n).fill(0); for(let [u,v] of edges){A[u]|=1<<v; A[v]|=1<<u}return A}
  function ranks(A){const N=1<<A.length, r=new Uint8Array(N);for(let m=1;m<N;m++){let b=m&-m,u=31-Math.clz32(b),v=m^b;r[m]=Math.max(r[v],1+r[v&~A[u]])}return r}
  function neighborhood(A,K){let n=K;for(let v=0;v<A.length;v++)if(K>>v&1)n|=A[v];return n}
  function aug(A,X,Y,C){const V=[],n=A.length;for(let v=0;v<n;v++)if(!(Y>>v&1)){V.push([v,0]);if(X>>v&1)V.push([v,1])}const E=[];for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){let [u,l]=V[i],[v,k]=V[j],xu=X>>u&1,xv=X>>v&1;let edge=xu&&xv?l!==k:xu?((A[u]>>v&1)&&l===(C>>v&1)):xv?((A[u]>>v&1)&&k===(C>>u&1)):A[u]>>v&1;if(edge)E.push([i,j])}const B=graph(V.length,E);return ranks(B)[(1<<V.length)-1]}
  function check(b,msg){if(!b)throw Error(msg)}
  let stats={graphs:0,splitPunctureInstances:0,actualAugmentedRanks:0,poolRankInequalities:0,singletonComparisons:0,shadowComparisons:0,vertexRamseyNecessaryChecks:0,strictOddPoolCases:0,oddCycles:[],passed:true};
  function run(A,X,Y,R,example=false){
    const n=A.length,W=(1<<n)-1,S=W^Y,O=S&~X,a=R[W];
    stats.splitPunctureInstances++;
    const traces=new Set(); for(const I of subs(S)){if(pc(I)!==a+1||R[I&~X]!==pc(I&~X))continue;let tr=0;for(let u=0;u<n;u++)if(((I&~X)>>u&1) && (A[u]&I&X))tr|=1<<u;check(tr!==0,"empty trace");traces.add(tr)}
    let noSingleton=true;for(let u=0;u<n;u++)if(O>>u&1){let D=Y|(neighborhood(A,1<<u)&O), q=R[W&~D], singleton=traces.has(1<<u);check(singleton===(q===a),"singleton equivalence");noSingleton&&=!singleton;stats.singletonComparisons++}
    const pools=[];for(const K of subs(O)){
      const D=Y|(neighborhood(A,K)&O),q=R[W&~D],r=a-q;let psi=255;
      for(const T of subs(K))psi=Math.min(psi,Math.max(R[T],R[K^T]));
      pools.push([K,q,r,psi]);
      if(R[K]===pc(K))for(const T of subs(K))if(pc(T)===r+1){check([...traces].some(tr=>(tr&~T)===0),"uniform trace shadow");stats.shadowComparisons++}
      if(noSingleton && psi>r && R[K]<=2*r)stats.strictOddPoolCases++;
    }
    let minRank=255;
    for(const C of subs(O)){
      const F=aug(A,X,Y,C);minRank=Math.min(minRank,F);stats.actualAugmentedRanks++;
      for(const [K,q,r,psi] of pools){
        const m=Math.max(R[K&C],R[K&~C]);check(F>=q+m,"pool inequality");stats.poolRankInequalities++;
        if(F<=a){check(psi<=r,"vertex Ramsey necessary");stats.vertexRamseyNecessaryChecks++}
      }
    }
    if(example)return {rank:a,splitVertices:pc(X),outsideRank:R[O],outsidePoolRank:R[X],psi:pools[0][3],singletonCount:[...traces].filter(t=>pc(t)===1).length,minimumAugmentedRank:minRank,traces:[...traces].sort((a,b)=>a-b)};
  }
  for(let n=1;n<=5;n++){
    const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    for(let e=0;e<1<<pairs.length;e++){
      const A=graph(n,pairs.filter((_,i)=>e>>i&1));let tf=true;
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if((A[i]>>j&1)&&(A[i]&A[j]))tf=false;
      if(!tf)continue;stats.graphs++;const W=(1<<n)-1,R=ranks(A);
      for(const X of subs(W))if(X&&R[X]===pc(X))for(const Y of subs(W^X))run(A,X,Y,R)
    }
  }
  for(let k=2;k<=7;k++){
    const n=2*k+1,A=graph(n,Array.from({length:n},(_,i)=>[i,(i+1)%n])),R=ranks(A),W=(1<<n)-1;
    let psi=255;for(const C of subs(W))psi=Math.min(psi,Math.max(R[C],R[W^C]));check(psi===Math.ceil((k+1)/2),"cycle psi");stats.oddCycles.push({n,psi})
  }
  const A=graph(8,[[0,1],[1,2],[2,3],[3,4],[4,0],[5,0],[5,2],[6,1],[6,3],[7,4]]);
  stats.example=run(A,224,0,ranks(A),true);check(stats.example.rank===4&&stats.example.singletonCount===0&&stats.example.psi===2&&stats.example.minimumAugmentedRank===5,"strict C5 example");
  stats.scope="Exhaustive labelled nonempty triangle-free graphs through five vertices, every nonempty independent split, every exterior puncture and coloring, and all exterior pools. Actual expanded graph deletion rank versus base graph pool ranks, explicit candidate traces; cycles 5..15 and strict eight-vertex C5 pool. Finite audit, not an asymptotic proof.";
  return stats;
}
console.log(JSON.stringify(audit(),null,2));
