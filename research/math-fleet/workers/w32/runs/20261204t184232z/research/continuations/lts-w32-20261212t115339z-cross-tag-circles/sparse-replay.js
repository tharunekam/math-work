function replaySparse(input) {
 const N=([x,y])=>x*x+y*y, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], conj=([x,y])=>[x,-y], det=([x,y],[u,v])=>x*v-y*u, mult=(v,k)=>v.map(x=>x*k), gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 function subsets(h,c){const out=[];function f(i,arr){if(arr.length===c){out.push(arr);return}for(let j=i;j<h;j++)f(j+1,arr.concat(j))}f(0,[]);return out}
 const key=s=>s.join(","),sz=x=>x.size,union=(a,b)=>new Set([...a,...b]),same=(a,b)=>sz(a)===sz(b)&&[...a].every(x=>b.has(x));
 let fields=0,edges=0,unionChecks=0,numeratorChecks=0,disjointEdges=0,fullUnionCases=0,allUnionCases=0,primeCount=0;const seen=new Set();
 for(const caseData of input.cases){
  const {h,c}=caseData,z=caseData.factors.map(x=>x.map(BigInt)),ps=z.map(N),Q=ps.reduce((a,b)=>a*b,1n),Q2=Q*Q;
  if(Q!==BigInt(caseData.Q))throw Error("Q mismatch");
  for(const p of ps){if(seen.has(p))continue;seen.add(p);for(let q=2n;q*q<=p;q++)if(p%q===0n)throw Error("composite");primeCount++}
  const sets=subsets(h,c),allUnions=subsets(h,2*c);
  for(const want of caseData.configs){
   const mode=want.mode,points=[];
   for(const U of sets){
    const S=new Set(U),P=U.reduce((a,b)=>a*ps[b],1n);
    for(let i=0;i<2**c;i++){
     const alpha=U.reduce((a,k,j)=>mul(a,i&(1<<j)?conj(z[k]):z[k]),[1n,0n]);
     const other=mode===0?[Q/P,0n]:Array.from({length:h},(_,j)=>j).filter(j=>!S.has(j)).reduce((a,j)=>mul(a,mul(z[j],z[j])),[1n,0n]);
     const a=mul(alpha,other);
     for(const sign of [1n,-1n])points.push({a:mult(a,sign),S,U,P,alpha:mult(alpha,sign),r:N(a)});
    }
   }
   const n=points.length,coords=new Set(points.map(x=>String(x.a)));
   if(coords.size!==n||points.some(({a:[x,y]})=>coords.has(String([-y,x]))))throw Error("overlap");
   const pal=new Map(),covered=new Set(),fullCovered=new Set(),fullLabels=new Set();let G=0n,R2=0n,minPin=n,maxFiber=0,dEdges=0,uChecks=0,fullSupportEdges=0,totalSupportSize=0;
   for(const a of points)if(a.r>R2)R2=a.r;
   function support(L){const denom=Q2/gcd(Q2,L);return new Set(ps.map((p,j)=>denom%p===0n?j:-1).filter(j=>j>=0))}
   for(const a of points){
    const pin=new Map();
    for(let j=0;j<n;j++){
     const b=points[j],L=a.r+b.r+2n*det(a.a,b.a);
     edges++;if(L<=0n)throw Error("distance");
     if(mode===0){if(L*a.P*b.P!==Q2*(a.P+b.P+2n*det(a.alpha,b.alpha)))throw Error("reciprocal numerator");numeratorChecks++}
     G=gcd(G,L);if(!pal.has(L))pal.set(L,support(L));pin.set(L,(pin.get(L)||0)+1);
     if([...b.S].every(x=>!a.S.has(x))){
      const S=union(a.S,b.S),K=key([...S].sort((x,y)=>x-y)),W=pal.get(L);
      if([...W].some(x=>!S.has(x)))throw Error("spurious support");
      dEdges++;totalSupportSize+=sz(W);if(same(W,S)){fullSupportEdges++;fullLabels.add(L);fullCovered.add(K)}
      if(j%2===1){
       const v=points[j-1],M=a.r+v.r+2n*det(a.a,v.a),T=pal.get(M);
       if(!same(union(W,T),S))throw Error("support union");
       uChecks++;covered.add(K);
      }
     }
    }
    minPin=Math.min(minPin,pin.size);for(const m of pin.values())maxFiber=Math.max(maxFiber,m);
   }
   const got={mode,n,K:pal.size,gcd:String(G),R2:String(R2),subperiod:R2<Q2,minPin,maxFiber,disjointPairs:dEdges,unionChecks:uChecks,coveredSets:covered.size,largeSupportLabels:[...pal.values()].filter(w=>sz(w)>=c).length,fullSupportEdges,fullSupportLabels:fullLabels.size,totalSupportSize,edges:n*n};
   for(const [k,v] of Object.entries(got)){if(v!==want[k])throw Error("field "+k+" "+v+" != "+want[k]);fields++}
   if(covered.size!==allUnions.length)throw Error("missing union");
   unionChecks+=uChecks;disjointEdges+=dEdges;fullUnionCases+=fullCovered.size;allUnionCases+=allUnions.length;
  }
 }
 return {configurations:input.summary.configs,fields,edges,unionChecks,numeratorChecks,disjointEdges,primeCount,fullUnionCases,allUnionCases};
}
console.log(JSON.stringify(replaySparse(require('./sparse-reciprocal.json')),null,2));
