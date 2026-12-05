// Two explicit nonextremal examples with genuine compressed Hall failure.
function targetedAudit(){
  const examples=[
    {name:"capacity-failure-safe-signing",n:10,S:[0,1,4,7],x:4,edges:[[0,2],[0,5],[0,9],[1,5],[1,6],[2,6],[2,8],[3,4],[3,5],[3,7],[4,6],[4,8],[4,9],[6,7],[7,8],[7,9]],expect:[[3,8],[3,9],[6,8,9]],expectSafe:true},
    {name:"compressed-property-B-obstruction",n:10,S:[2,5,6,8],x:2,edges:[[0,2],[0,8],[1,2],[1,6],[1,7],[2,4],[2,9],[3,4],[3,6],[3,8],[4,5],[5,7],[5,9],[6,9],[7,8]],expect:[[0,1],[0,4],[0,9],[1,4,9]],expectSafe:false}];
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const pc=x=>{let a=0;while(x){x&=x-1;a++}return a};
  const bits=x=>{let a=[];for(let i=0;x;x>>>=1,i++)if(x&1)a.push(i);return a};
  const mask=a=>a.reduce((s,x)=>s|(1<<x),0);
  const rank=(adj,mask)=>{const memo=new Map([[0,0]]);function go(s){if(memo.has(s))return memo.get(s);const v=31-Math.clz32(s&-s),r=s&~(1<<v);const k=Math.max(go(r),1+go(r&~adj[v]));memo.set(s,k);return k}return go(mask)};
  const res=[];
  for(const e of examples){
    const {n,S,x,edges}=e,adj=Array(n).fill(0);for(const [u,v] of edges){adj[u]|=1<<v;adj[v]|=1<<u}
    assert(!edges.some(([u,v])=>adj[u]&adj[v]),"triangle");
    const full=(1<<n)-1,s=mask(S),a=rank(adj,full),ind=[];
    for(let I=0;I<=full;I++)if(bits(I).every(v=>!(adj[v]&I)))ind.push(I);
    assert(a===4&&pc(s)===a&&ind.includes(s),"reference");
    const uRows=ind.filter(U=>!(U&s)).map(U=>({U,d:pc(U)-S.filter(v=>v!==x&&(adj[v]&U)).length,trace:U&adj[x]}));
    const positive=uRows.filter(r=>r.d>0);
    assert(positive.every(r=>r.d===1&&pc(r.trace)>=2),"local eligibility");
    const traces=[...new Set(positive.map(r=>r.trace))].sort((a,b)=>a-b);
    const compressed=traces.filter(t=>!traces.some(u=>u!==t&&(t&u)===u));
    assert(JSON.stringify(compressed)===JSON.stringify(e.expect.map(mask).sort((a,b)=>a-b)),"compression");
    const maxTrace=[...new Set(ind.filter(I=>pc(I)===a&&!(I&(1<<x))).map(I=>I&adj[x]))];
    assert(JSON.stringify([...maxTrace].sort((a,b)=>a-b))===JSON.stringify(traces),"independent max-set trace check");
    const ns=bits(adj[x]);let safe=[],ranks={},comparisons=0;
    for(let t=0;t<(1<<ns.length);t++){
      const F=ns.reduce((m,v,i)=>m|((t>>i)&1?1<<v:0),0),mixed=T=>!!(T&F)&&!!(T&~F);
      const ok=compressed.every(mixed);
      assert(ok===positive.every(r=>mixed(r.trace)),"compressed equivalence");
      const aa=Array(n+1).fill(0),add=(u,v)=>{aa[u]|=1<<v;aa[v]|=1<<u};
      add(x,n);
      for(const [u,v] of edges){if(u===x)add(F&(1<<v)?n:x,v);else if(v===x)add(F&(1<<u)?n:x,u);else add(u,v)}
      const ar=rank(aa,(1<<(n+1))-1);
      const pr=Math.max(...uRows.map(r=>a+r.d-(mixed(r.trace)?1:0)));
      assert(ar===pr&&ok===(ar===a),"rank profile");
      ranks[ar]=(ranks[ar]||0)+1;comparisons++;
      if(ok)safe.push(bits(F));
    }
    assert((safe.length>0)===e.expectSafe,"safe");
    assert(compressed.length>2&&compressed.some(t=>pc(t)===2),"capacity failure every threshold");
    res.push({name:e.name,vertices:n,edges,S,x,a,independentSets:ind.length,maximumSets:ind.filter(I=>pc(I)===a).length,positiveDemands:positive.length,distinctTraces:traces.map(bits),undominatedTraces:compressed.map(bits),signingComparisons:comparisons,rankDistribution:ranks,safeSignings:safe,allIndividualEligibleAtThreshold2:true,thresholdCapacityFailed:true});
  }
  return {examples:res,passed:true};
}
console.log(JSON.stringify(targetedAudit(), null, 2));
