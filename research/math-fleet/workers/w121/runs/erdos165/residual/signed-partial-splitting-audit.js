// Independent projection-parity and actual-graph rank regression.
function audit(maxN=5) {
  const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n};
  const vertices=mask=>{let r=[];for(let x=mask;x;x&=x-1)r.push(31-Math.clz32(x&-x));return r};
  function independent(adj,S) {for(const u of vertices(S))if(adj[u]&S)return false;return true}
  function rank(adj,S) {
    const memo=new Map([[0,0]]);
    function go(T){if(memo.has(T))return memo.get(T);const bit=T&-T,u=31-Math.clz32(bit),R=T^bit;
      const ans=Math.max(go(R),1+go(R&~adj[u]));memo.set(T,ans);return ans}
    return go(S)
  }
  const res={maxN,graphs:0,splitPunctures:0,signings:0,rankComparisons:0,triangleChecks:0,dimensionChecks:0,oversizedPunctures:0,oversizedSignings:0,nonzeroCoverChecks:0,singleVertexTraceChecks:0,positiveExcessCandidates:0,passed:true};
  const M=[0,2,5,8,13,17];
  for(let n=0;n<=maxN;n++){
    const all=(1<<n)-1,pairs=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    for(let G=0;G<(1<<pairs.length);G++){
      const base=Array(n).fill(0),edges=[];
      for(let i=0;i<pairs.length;i++)if((G>>i)&1){const [u,v]=pairs[i];base[u]|=1<<v;base[v]|=1<<u;edges.push([u,v])}
      if(edges.some(([u,v])=>base[u]&base[v]))continue;
      res.graphs++;
      const a=rank(base,all);
      for(let U=all;;U=(U-1)&all){
        for(let X=U;;X=(X-1)&U){
          res.splitPunctures++;
          const signed=edges.filter(([u,v])=>(U>>u&1)&&(U>>v&1)&&((X>>u&1)||(X>>v&1)));
          const m=signed.length, limit=1<<m, records=[];
          for(let W=U;;W=(W-1)&U){
            if(independent(base,W&~X)){
              const P=W&X, p=pc(P),ix=[];
              for(let k=0;k<m;k++){const [u,v]=signed[k];if((W>>u&1)&&(W>>v&1))ix.push(k)}
              let c=0,b=0,left=P;
              while(left){let component=left&-left,front=component;
                while(front){let next=0;for(const u of vertices(front))next|=base[u];next&=P&~component;component|=next;front=next}
                c++; if(vertices(component).some(u=>base[u]&(W&~X)))b++;
                left&=~component;
              }
              const gamma=ix.length-p+c-b;
              if(gamma<0||gamma>m)throw Error("bad excess");
              records.push({W,P,ix,gamma,count:0,k:pc(W)});
              if(gamma>0)res.positiveExcessCandidates++;
            }
            if(W===0)break;
          }
          const oversized=pc(U)+pc(X)>M[a];
          if(oversized)res.oversizedPunctures++;
          const fits=(rec,t)=>{
            const label=Array(n).fill(-1);
            for(const u of vertices(rec.W&~X))label[u]=0;
            // Propagate parity constraints, assigning one free component root at a time.
            for(;;){
              let progress=false;
              for(const k of rec.ix){
                const [u,v]=signed[k],s=(t>>k)&1;
                if(label[u]>=0&&label[v]>=0){if((label[u]^label[v])!==s)return false}
                else if(label[u]>=0){label[v]=label[u]^s;progress=true}
                else if(label[v]>=0){label[u]=label[v]^s;progress=true}
              }
              if(progress)continue;
              const r=vertices(rec.P).find(u=>label[u]<0);
              if(r===undefined)return true;
              label[r]=0;
            }
          };
          for(let t=0;t<limit;t++){
            const adj=Array(2*n).fill(0),active=U|(X<<n);
            const link=(u,v)=>{adj[u]|=1<<v;adj[v]|=1<<u};
            for(const u of vertices(X))link(u,u+n);
            for(const [u,v] of edges)if((U>>u&1)&&(U>>v&1)&&!(X>>u&1)&&!(X>>v&1))link(u,v);
            for(let k=0;k<m;k++){const [u,v]=signed[k],s=t>>k&1;
              for(let i=0;i<=((X>>u)&1);i++)for(let j=0;j<=((X>>v)&1);j++)if((i^j)!==s)link(u+i*n,v+j*n)}
            for(const u of vertices(active))for(const v of vertices(adj[u]))if(adj[u]&adj[v])throw Error("triangle");
            res.triangleChecks++;
            let projected=0;
            for(const rec of records)if(fits(rec,t)){rec.count++;projected=Math.max(projected,rec.k)}
            const actual=rank(adj,active);
            if(actual!==projected)throw Error(JSON.stringify({n,G,U,X,t,actual,projected}));
            res.signings++;res.rankComparisons++;
            if(oversized){if(actual<=a)throw Error("oversized rank");res.oversizedSignings++}
          }
          for(const rec of records){
            if(rec.count!==(1<<(m-rec.gamma)))throw Error("dimension count");
            res.dimensionChecks++;
          }
          if(oversized){
            const candidates=records.filter(r=>r.k===a+1);
            const nonzero=candidates.reduce((z,r)=>z+r.count-1,0);
            if(nonzero<limit-1||candidates.length===0)throw Error("cover");
            res.nonzeroCoverChecks++;
            if(U===all&&pc(X)===1){
              const v=vertices(X)[0],d=pc(base[v]),trace=new Set(candidates.map(r=>r.W&base[v]));
              if(trace.has(0))throw Error("empty trace");
              const mass=[...trace].reduce((z,T)=>z+(1<<(d+1-pc(T)))-2,0);
              if(mass<(1<<d)-2)throw Error("trace cover");
              res.singleVertexTraceChecks++;
            }
          }
          if(X===0)break;
        }
        if(U===0)break;
      }
    }
  }
  return res;
}
console.log(JSON.stringify(audit(5), null, 2));
