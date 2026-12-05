// Exhaustive labelled triangle-free graphs through six vertices.
// Exact finite regression, not a proof of a Ramsey asymptotic.
function audit(maxN=6) {
  const out={maxN,graphs:0,independentPunctures:0,blockers:0,grafts:0,
    rankComparisons:0,envelopeChecks:0,extremalChecks:0,matchingGrafts:0,
    positiveDeficitMatchingGrafts:0,extremalPositiveDeficitMatchingGrafts:0,
    firstPositiveDeficitMatching:null,passed:true};
  const pc=x=>{let k=0;while(x){x&=x-1;k++}return k};
  const bit=x=>31-Math.clz32(x&-x);
  const subs=x=>{const a=[];for(let y=x;;y=(y-1)&x){a.push(y);if(!y)return a}};
  const indep=(adj,m)=>{for(let t=m;t;t&=t-1){const v=bit(t);if(adj[v]&m)return false}return true};
  const tri=adj=>{for(let u=0;u<adj.length;u++)for(let t=adj[u];t;t&=t-1)
      if(adj[u]&adj[bit(t)])return false;return true};
  function rankDP(adj,weights){
    const memo=new Int16Array(1<<adj.length);memo.fill(-1);memo[0]=0;
    function r(m){if(memo[m]>=0)return memo[m];const v=bit(m),s=m&~(1<<v);
      return memo[m]=Math.max(r(s),weights[v]+r(s&~adj[v]))}
    return r;
  }
  // Independent explicit-mask method, separate from deletion recurrence.
  function maskRanks(adj){
    const rank=new Int16Array(1<<adj.length);
    const is=new Uint8Array(1<<adj.length);
    for(let m=0;m<rank.length;m++)if(indep(adj,m)){rank[m]=pc(m);is[m]=1}
    for(let m=1;m<rank.length;m++)for(let t=m;t;t&=t-1)
      rank[m]=Math.max(rank[m],rank[m&~(1<<bit(t))]);
    return [rank,is];
  }
  const M=[0,2,5,8]; // R(3,a+1)-1 for a=0,1,2,3.
  for(let n=0;n<=maxN;n++){
    const N=(1<<n)-1, edges=[];
    for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edges.push([u,v]);
    for(let gm=0;gm<(1<<edges.length);gm++){
      const adj=Array(n).fill(0);
      for(let i=0;i<edges.length;i++)if(gm&(1<<i)){let [u,v]=edges[i];adj[u]|=1<<v;adj[v]|=1<<u}
      if(!tri(adj))continue;
      out.graphs++;
      const [rank,is]=maskRanks(adj),a=rank[N],r=rankDP(adj,Array(n).fill(1));
      for(let m=0;m<=N;m++)if(r(m)!==rank[m])throw Error("old rank mismatch");
      const s=a<M.length?M[a]-n:null;
      if(s!==null&&s<0)throw Error("bad envelope");
      for(let Z=0;Z<=N;Z++)if(is[Z]){
        out.independentPunctures++;const W=N^Z;
        for(const A of subs(W))if(is[A]){
          out.blockers++;const C=subs(Z).filter(x=>pc(x)===1&&(adj[bit(x)]&A)).reduce((x,y)=>x|y,0);
          const R=Z^C,d=a-rank[W&~A],allowed=[];
          for(let u=0;u<n;u++)if(C&(1<<u))
            for(let v=u+1;v<n;v++)if((C&(1<<v))&&!(adj[u]&adj[v]))allowed.push([u,v]);
          for(let km=0;km<(1<<allowed.length);km++){
            const K=Array(n).fill(0);
            for(let i=0;i<allowed.length;i++)if(km&(1<<i)){let [u,v]=allowed[i];K[u]|=1<<v;K[v]|=1<<u}
            if(!tri(K))continue;
            out.grafts++;
            const aug=adj.map((x,i)=>x|K[i]|(((A|R)&(1<<i))?1<<n:0));
            aug.push(A|R);
            if(!tri(aug))throw Error("triangle in augmentation");
            const m=s===null?1:s+1;
            const actual=rankDP(aug,[...Array(n).fill(1),m])((1<<(n+1))-1);
            let oldPlus=0,b=0,base=0;
            for(const J of subs(Z))if(indep(K,J)){
              let U=0;for(let t=J;t;t&=t-1)U|=adj[bit(t)];
              base=Math.max(base,pc(J)+rank[W&~U]);
              if(!(J&R)){b=Math.max(b,pc(J));oldPlus=Math.max(oldPlus,pc(J)+rank[W&~(U|A)])}
            }
            if(base>a||actual!==Math.max(base,m+oldPlus))throw Error("graft rank mismatch");
            out.rankComparisons++;
            if(s!==null){
              out.envelopeChecks++;if(s===0)out.extremalChecks++;
              if(actual<=a||oldPlus<a-s||d>s+b)throw Error("envelope bound failed");
            }
            if(km&&K.every(x=>pc(x)<=1)){
              out.matchingGrafts++;if(b!==pc(C)-pc(km))throw Error("matching rank mismatch");
              if(d>0){out.positiveDeficitMatchingGrafts++;if(s===0)out.extremalPositiveDeficitMatchingGrafts++;
                if(!out.firstPositiveDeficitMatching)out.firstPositiveDeficitMatching={n,gm,Z,A,C,km,a,s,d,b}}
            }
          }
        }
      }
    }
  }
  return out;
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(),null,2));
