// Exact finite audit; no asymptotic or Lean verification claim. Run with Node.js.
function audit(maxN=6) {
  const out={maxN,graphs:0,maximumSets:0,vertexExtensionChecks:0,forcedEdgeChecks:0,activationAtGap:0,activationOneLater:0,firstStrictExample:null,referenceCuts:0,resilienceComparisons:0};
  const require=(x,m)=>{if(!x)throw Error(m)};
  for(let n=0;n<=maxN;n++){
    const size=1<<n, full=size-1, pc=new Uint8Array(size);
    for(let i=1;i<size;i++)pc[i]=pc[i>>1]+(i&1);
    const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    for(let em=0;em<(1<<edges.length);em++){
      const adj=new Uint8Array(n);
      for(let i=0;i<edges.length;i++)if(em&(1<<i)){let [u,v]=edges[i];adj[u]|=1<<v;adj[v]|=1<<u;}
      let tf=true;for(let u=0;u<n&&tf;u++)for(let v=u+1;v<n;v++)if((adj[u]&(1<<v))&&(adj[u]&adj[v])){tf=false;break;}
      if(!tf)continue;
      out.graphs++;
      const ind=new Uint8Array(size),alpha=new Uint8Array(size),inds=[];ind[0]=1;inds.push(0);
      for(let m=1;m<size;m++){
        const bit=m&-m,v=31-Math.clz32(bit),r=m^bit;
        ind[m]=ind[r]&&!(adj[v]&r)?1:0;
        if(ind[m])inds.push(m);
        alpha[m]=Math.max(alpha[r],1+alpha[r&~adj[v]]);
      }
      const a=alpha[full],delta=Array(a+1).fill(n+1);
      for(let m=0;m<size;m++)for(let s=0;s<=a-alpha[m];s++)delta[s]=Math.min(delta[s],n-pc[m]);
      inds.sort((p,q)=>pc[q]-pc[p]);
      const gap=new Uint8Array(n);
      for(let v=0;v<n;v++){
        const b=1<<v, maxContaining=pc[inds.find(I=>I&b)];
        gap[v]=a-maxContaining;
        require(maxContaining===1+alpha[full&~(adj[v]|b)],"extension identity");
        require(pc[adj[v]|b]>=delta[gap[v]+1],"closed neighborhood resilience");
        out.vertexExtensionChecks++;
      }
      function inject(X,Y) {
        if(!X)return true;
        const b=X&-X,v=31-Math.clz32(b);
        let opts=adj[v]&Y;
        while(opts){const u=opts&-opts;opts^=u;if(inject(X^b,Y^u))return true;}
        return false;
      }
      for(const S of inds){
        if(pc[S]!==a)break;out.maximumSets++;
        for(let x=0;x<n;x++)if(!(S&(1<<x))){
          let ns=adj[x]&S;require(ns!==0,"maximum set dominates");
          while(ns){
            const ub=ns&-ns,u=31-Math.clz32(ub);ns^=ub;const xb=1<<x;
            const I=inds.find(J=>(J&xb)&&!(J&ub)&&inject((J&~S)^xb,(S&~J)^ub));
            require(I!==undefined,"forced matching exists");
            const rho=a-pc[I];require(gap[x]<=rho&&rho<=gap[x]+1,"activation window");
            out.forcedEdgeChecks++;
            if(rho===gap[x])out.activationAtGap++;
            else{out.activationOneLater++;if(out.firstStrictExample===null)out.firstStrictExample={n,edges:edges.filter((_,i)=>em&(1<<i)),S,x,u,gap:gap[x],rho};}
          }
        }
        for(let T=(S-1)&S;T;T=(T-1)&S){
          let A=T,B=S^T,X=0;
          for(let x=0;x<n;x++)if(!(S&(1<<x))){
            const p=adj[x]&S,b=1<<x;
            if(!(p&~T))A|=b;else if(!(p&T))B|=b;else X|=b;
          }
          require((A|B|X)===full&&!(A&B)&&!(A&X)&&!(B&X),"partition");
          const w=pc[T];require(alpha[A]===w&&alpha[B]===a-w,"reference capacities");
          require(pc[A]+pc[X]>=delta[w],"first deletion resilience");
          require(pc[B]+pc[X]>=delta[a-w],"second deletion resilience");
          out.referenceCuts++;out.resilienceComparisons+=2;
        }
      }
    }
  }
  out.passed=true;return out;
}
console.log(JSON.stringify(audit(), null, 2));
