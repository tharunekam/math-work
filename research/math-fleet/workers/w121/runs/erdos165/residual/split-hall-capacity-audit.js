// Exact finite regression; no asymptotic claim.
function audit(maxN=5) {
  function assert(x,m){if(!x)throw Error(m)}
  const pc=x=>{let c=0;for(;x;x&=x-1)c++;return c};
  const bits=x=>{let a=[];for(let i=0;x;x>>>=1,i++)if(x&1)a.push(i);return a};
  const subs=x=>{let a=[];for(let s=x;;s=(s-1)&x){a.push(s);if(!s)return a}};
  const rank=(adj,mask)=>{const memo=new Map([[0,0]]);function go(s){if(memo.has(s))return memo.get(s);const v=31-Math.clz32(s&-s);const r=s&~(1<<v),z=Math.max(go(r),1+go(r&~adj[v]));memo.set(s,z);return z}return go(mask)};
  function maxflow(rows,xs,caps){
    const m=rows.length,k=xs.length,N=m+k+2,T=N-1,cap=Array.from({length:N},()=>Array(N).fill(0));
    rows.forEach((r,i)=>{cap[0][i+1]=r.d;xs.forEach((x,j)=>{if(r.elig&(1<<x))cap[i+1][1+m+j]=1})});
    xs.forEach((x,j)=>cap[1+m+j][T]=caps[x]);
    let flow=0;
    for(;;){let par=Array(N).fill(-1),q=[0];par[0]=0;
      for(let i=0;i<q.length&&par[T]<0;i++){const v=q[i];for(let u=0;u<N;u++)if(par[u]<0&&cap[v][u]>0){par[u]=v;q.push(u)}}
      if(par[T]<0)return flow;
      let f=Infinity;for(let v=T;v;v=par[v])f=Math.min(f,cap[par[v]][v]);
      for(let v=T;v;v=par[v]){cap[par[v]][v]-=f;cap[v][par[v]]+=f}flow+=f;
    }
  }
  const out={maxN,graphs:0,maximumSets:0,splitPunctures:0,signings:0,rankComparisons:0,flowCutComparisons:0,positiveDemandInstances:0,feasiblePositiveDemand:0,locallyEligibleInfeasible:0,extremalOversize:0,extremalOversizeFeasible:0,capacityWitnessChecks:0,firstFeasiblePositive:null,passed:false};
  for(let n=0;n<=maxN;n++){
    const full=(1<<n)-1,edges=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edges.push([u,v]);
    for(let g=0;g<(1<<edges.length);g++){
      const adj=Array(n).fill(0);for(let e=0;e<edges.length;e++)if(g&(1<<e)){let [u,v]=edges[e];adj[u]|=1<<v;adj[v]|=1<<u}
      if(edges.some(([u,v])=>(adj[u]&(1<<v))&&(adj[u]&adj[v])))continue;
      out.graphs++;
      const indep=subs(full).filter(s=>bits(s).every(v=>!(adj[v]&s))),a=Math.max(...indep.map(pc));
      assert(a===rank(adj,full),"base rank");
      for(const S of indep.filter(s=>pc(s)===a)){
        out.maximumSets++;
        for(const X of subs(S).filter(Boolean))for(const Y of subs(full&~S)){
          out.splitPunctures++;
          const xs=bits(X),ordinary=full&~Y,outs=ordinary&~S,us=indep.filter(u=>!(u&~outs));
          const coords=[];for(const x of xs)for(const v of bits(adj[x]&outs))coords.push([x,v]);
          const profile=us.map(U=>{const p=bits(S&~X).filter(v=>adj[v]&U).length;return {U,d:pc(U)-p}});
          let safe=false;
          for(let t=0;t<(1<<coords.length);t++){
            const aa=Array(2*n).fill(0);function add(u,v){aa[u]|=1<<v;aa[v]|=1<<u}
            let mask=ordinary|(X<<n);
            for(const x of xs)add(x,x+n);
            for(const [u,v] of edges)if((adj[u]&(1<<v))&&(ordinary&(1<<u))&&(ordinary&(1<<v))&&!(X&((1<<u)|(1<<v))))add(u,v);
            const c0=Array(n).fill(0),c1=Array(n).fill(0);
            coords.forEach(([x,v],i)=>{const bit=(t>>i)&1;add(x+bit*n,v);(bit?c1:c0)[x]|=1<<v});
            const ar=rank(aa,mask);
            let pr=a;
            for(const {U,d} of profile){const mixed=xs.filter(x=>(c0[x]&U)&&(c1[x]&U)).length;pr=Math.max(pr,a+d-mixed)}
            assert(ar===pr,"split rank profile");out.signings++;out.rankComparisons++;if(ar===a)safe=true;
          }
          for(const threshold of [2,3]){
            const caps=Array(n).fill(2**(threshold-1)),rows=profile.filter(r=>r.d>0).map(r=>({...r,elig:xs.reduce((s,x)=>s|(pc(adj[x]&r.U)>=threshold?1<<x:0),0)}));
            const demand=rows.reduce((s,r)=>s+r.d,0),flow=maxflow(rows,xs,caps);
            let mincut=Infinity,best=0;
            for(const J of subs(X)){
              const cut=pc(J)*caps[0]+rows.reduce((s,r)=>s+Math.min(r.d,pc(r.elig&~J)),0);
              if(cut<mincut){mincut=cut;best=J}
            }
            assert(flow===mincut,"flow/cut");out.flowCutComparisons++;
            if(demand)out.positiveDemandInstances++;
            if(flow===demand){
              assert(safe,"capacity certificate must admit a safe signing");
              if(demand){out.feasiblePositiveDemand++;if(!out.firstFeasiblePositive)out.firstFeasiblePositive={n,g,S,X,Y,threshold,demand,flow}}
            }else{
              const B=rows.filter(r=>r.d>pc(r.elig&~best));
              const lhs=B.reduce((s,r)=>s+r.d,0),rhs=xs.reduce((s,x)=>s+Math.min(caps[x],B.filter(r=>r.elig&(1<<x)).length),0);
              assert(lhs>rhs,"Hall violation");out.capacityWitnessChecks++;
              if(rows.every(r=>r.d<=pc(r.elig)))out.locallyEligibleInfeasible++;
            }
            if([0,2,5,8,13,17][a]===n&&pc(X)>pc(Y)){
              out.extremalOversize++;
              if(flow===demand)out.extremalOversizeFeasible++;
              assert(flow<demand&&!safe,"extremal obstruction");
            }
          }
        }
      }
    }
  }
  out.passed=true;return out
}
console.log(JSON.stringify(audit(Number(process.argv[2] || 5)), null, 2));
