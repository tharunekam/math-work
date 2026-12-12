function sparseReciprocal() {
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b,neg=([a,b])=>[-a,-b],conj=([a,b])=>[a,-b],gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a<0n?-a:a},pop=x=>{let c=0;while(x){c+=x&1;x>>=1}return c};
 const pools=[[[1,2],[3,2],[1,4],[5,2],[1,6],[5,4],[7,2],[5,6]],[[1,2],[3,2],[5,8],[9,4],[7,10],[15,4],[15,28],[3,100]]];
 const cases=[],summary={cases:0,configs:0,edges:0,disjointPairs:0,unionChecks:0,coveredSets:0,allBetter:true,allPrimitive:true,allSubperiod:true};
 for(const pool of pools)for(const h of [4,6,8])for(let c=1;c<=Math.min(3,h/2);c++){
  const z=pool.slice(0,h).map(a=>a.map(BigInt)),ps=z.map(norm),Q=ps.reduce((a,b)=>a*b,1n),qs=ps.map(p=>p*p),full=(1<<h)-1;
  for(const p of ps)for(let d=2n;d*d<=p;d++)if(p%d===0n)throw Error("prime");
  const masks=[];for(let x=0;x<=full;x++)if(pop(x)===c)masks.push(x);
  const wordSpecs=[];for(const U of masks)for(let v=U;;v=(v-1)&U){wordSpecs.push({U,v});if(v===0)break}
  const allConfigs=[];
  for(let mode=0;mode<2;mode++){
   const points=[],cleanMasks=[],norms=[];for(const {U,v} of wordSpecs){
    let a=[1n,0n];for(let i=0;i<h;i++){
     const pi=z[i],f=(U&(1<<i))?(v&(1<<i)?conj(pi):pi):(mode===0?[ps[i],0n]:mul(pi,pi));a=mul(a,f)
    }
    points.push(a,neg(a));cleanMasks.push(U,U);norms.push(norm(a),norm(a))
   }
   const n=points.length,S=new Set(points.map(String));if(S.size!==n||points.some(([x,y])=>S.has(String([-y,x]))))throw Error("disjoint");
   const R2=norms.reduce((a,b)=>a>b?a:b,0n),pal=new Map(),covered=new Set(),fullLabels=new Set();let G=0n,disjointPairs=0,unionChecks=0,fullSupportEdges=0,totalSupportSize=0,minPin=n,maxFiber=0;
   function support(d){let x=0;for(let q=0;q<h;q++)if(d%qs[q]!==0n)x|=1<<q;return x}
   for(let i=0;i<n;i++){
    const [a,b]=points[i],U=cleanMasks[i],pin=new Map();
    for(let j=0;j<n;j+=2){
     const [x,y]=points[j],V=cleanMasks[j],d=(a+y)**2n+(b-x)**2n,e=(a-y)**2n+(b+x)**2n,disjoint=(U&V)===0;
     for(const L of [d,e]){G=gcd(G,L);if(!pal.has(L))pal.set(L,support(L));pin.set(L,(pin.get(L)||0)+1)}
     if(disjoint){const S=U|V,W=pal.get(d),T=pal.get(e);if((W|T)!==S)throw Error("union support");
      if((W&~S)||(T&~S))throw Error("support outside union");
      covered.add(S);disjointPairs+=2;unionChecks++;
      for(const [L,Z] of [[d,W],[e,T]]){totalSupportSize+=pop(Z);if(Z===S){fullSupportEdges++;fullLabels.add(L)}}
     }
    }
    minPin=Math.min(minPin,pin.size);for(const m of pin.values())maxFiber=Math.max(maxFiber,m);
   }
   const num2c=Array.from({length:full+1},(_,i)=>i).filter(x=>pop(x)===2*c).length;
   if(covered.size!==num2c)throw Error("cover");
   const largeSupportLabels=[...pal.values()].filter(w=>pop(w)>=c).length;
   const maxCoverage=masks.filter(x=>(x&((1<<c)-1))===0).length;
   if(largeSupportLabels*maxCoverage<covered.size)throw Error("counting theorem");
   const record={mode,n,K:pal.size,gcd:String(G),R2:String(R2),subperiod:R2<Q*Q,minPin,maxFiber,disjointPairs,unionChecks,coveredSets:covered.size,largeSupportLabels,fullSupportEdges,fullSupportLabels:fullLabels.size,totalSupportSize,edges:n*n};
   allConfigs.push(record);summary.configs++;summary.edges+=record.edges;summary.disjointPairs+=disjointPairs;summary.unionChecks+=unionChecks;summary.coveredSets+=record.coveredSets;summary.allPrimitive&&=G===2n;summary.allSubperiod&&=record.subperiod;
  }
  if(allConfigs[0].R2!==allConfigs[1].R2||allConfigs[0].n!==allConfigs[1].n)throw Error("unmatched");
  summary.allBetter&&=allConfigs[0].K<allConfigs[1].K;
  cases.push({h,c,primes:ps.map(String),factors:z.map(x=>x.map(String)),Q:String(Q),configs:allConfigs});summary.cases++;
 }
 return {summary,cases};
}
console.log(JSON.stringify(sparseReciprocal(),null,2));
