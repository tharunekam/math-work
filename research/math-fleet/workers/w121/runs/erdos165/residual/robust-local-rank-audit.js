function audit() {
  const pc=m=>{let n=0;for(;m;m&=m-1)n++;return n};
  const low=m=>31-Math.clz32(m&-m);
  const bits=m=>{let a=[];for(;m;m&=m-1)a.push(low(m));return a};
  const subs=m=>{let a=[];for(let t=m;;t=(t-1)&m){a.push(t);if(!t)break}return a};
  const ranker=adj=>{let memo=new Map([[0,0]]);const f=m=>{if(memo.has(m))return memo.get(m);let v=low(m),s=m&~(1<<v),r=Math.max(f(s),1+f(s&~adj[v]));memo.set(m,r);return r};return f};
  const graph=(n,edges)=>{const A=Array(n).fill(0);for(const [u,v] of edges){A[u]|=1<<v;A[v]|=1<<u}return A};
  const stats={graphs:0,edgeCriticalGraphs:0,localRankLockChecks:0,criticalEdgeChecks:0,splitInstances:0,signings:0,punctureRankChecks:0,robustEdgeChecks:0,robustMatchingChecks:0,layerBounds:0,safeCoordinated:0,coordinatedLayerBounds:0,prunedGraphsChecked:0,prunedSplitChecks:0,matchingStrictAgainstPairBound:0};
  let examples={};
  function inspect(A) {
    const n=A.length,W=(1<<n)-1,alpha=ranker(A),a=alpha(W),S=subs(W),independent=m=>alpha(m)===pc(m),closed=m=>bits(m).reduce((z,v)=>z|A[v],m);
    if(!a)return;
    stats.graphs++;
    let costs=Array(a+1).fill(n+1);for(const z of S){const r=a-alpha(W&~z);for(let i=0;i<=r;i++)costs[i]=Math.min(costs[i],pc(z))}
    const edges=[];for(let x=0;x<n;x++)for(let u=x+1;u<n;u++)if(A[x]&(1<<u))edges.push([x,u]);
    let crit=new Set();for(const [x,u] of edges){let B=A.slice();B[x]&=~(1<<u);B[u]&=~(1<<x);if(ranker(B)(W)>a)crit.add(`${x},${u}`);if(a>=2&&pc(closed((1<<x)|(1<<u)))<costs[2]){if(!crit.has(`${x},${u}`))throw Error("low-cost edge not critical");stats.criticalEdgeChecks++}}
    if(crit.size===edges.length)stats.edgeCriticalGraphs++;
    let pr=A.slice();for(const [x,u] of edges){let B=pr.slice();B[x]&=~(1<<u);B[u]&=~(1<<x);if(ranker(B)(W)===a)pr=B}
    let pa=ranker(pr);
    for(const z of S)if(pa(W&~z)<alpha(W&~z))throw Error("pruning decreases deletion rank");
    for(let x=0;x<n;x++)for(let u=x+1;u<n;u++)if(pr[x]&(1<<u)){let B=pr.slice();B[x]&=~(1<<u);B[u]&=~(1<<x);if(ranker(B)(W)!==a+1)throw Error("pruning not critical")}
    stats.prunedGraphsChecked++;
    for(const K of S){let r=alpha(K);if(r>=a)continue;const N=closed(K);for(const Y of subs(W&~K)){const Z=N|Y;if(pc(Z)<costs[r+1]){if(alpha(W&~Z)!==a-r)throw Error("local rank lock");stats.localRankLockChecks++}}}
    for(const X of S){if(!X||!independent(X))continue;const O=W&~X,xs=bits(X),os=bits(O);if(!O)continue;
      const cross=[];for(const x of xs)for(const u of bits(A[x]&O))cross.push([x,u]);if(cross.length>14)continue;
      stats.splitInstances++;
      const extras=new Map(xs.map((x,j)=>[x,n+j]));const all=(1<<(n+xs.length))-1;
      const criticalCross=cross.some(([x,u])=>crit.has(`${Math.min(x,u)},${Math.max(x,u)}`));
      const pairZ=cross.map(([x,u])=>({x,u,z:closed((1<<x)|(1<<u))}));
      const matchingZ=[];for(const K of subs(W)){if(!K||!((K&X)&&(K&O)))continue;let ks=bits(K),r=ks.length/2;if(r>=a||ks.length%2)continue;if(ks.some(v=>pc(A[v]&K)!==1))continue;if(pc(K&X)!==r)continue;matchingZ.push({K,z:closed(K),r});}
      const punctures=subs(O).map(Y=>{
        const b=pc(Y);
        const robust=a>=2&&pairZ.some(p=>!(Y&(1<<p.u))&&pc(p.z|Y)<costs[2]);
        const survivingCritical=pairZ.some(p=>!(Y&(1<<p.u))&&alpha(W&~(p.z|Y))>=a-1);
        const match=matchingZ.some(p=>!(Y&p.K)&&pc(p.z|Y)<costs[p.r+1]);
        if(match&&!robust){stats.matchingStrictAgainstPairBound++;if(!examples.matchingStrict)examples.matchingStrict={A,X,Y,a,costs,K:matchingZ.find(p=>!(Y&p.K)&&pc(p.z|Y)<costs[p.r+1]).K}}
        return {Y,b,robust,survivingCritical,match};
      });
      for(let sign=0;sign<1<<cross.length;sign++){
        stats.signings++;
        const B=Array(n+xs.length).fill(0),add=(x,u)=>{B[x]|=1<<u;B[u]|=1<<x};
        for(const [u,v] of edges)if((O&(1<<u))&&(O&(1<<v)))add(u,v);
        const color0=Array(n).fill(0),color1=Array(n).fill(0),excolor=Array(n).fill(-1);let coordinated=true;
        for(let j=0;j<cross.length;j++){const [x,u]=cross[j],s=(sign>>j)&1;if(excolor[u]>=0&&excolor[u]!==s)coordinated=false;excolor[u]=s;add(s?extras.get(x):x,u);(s?color1:color0)[x]|=1<<u}
        for(const x of xs)for(const y of xs)if(!(color0[x]&color1[y]))add(x,extras.get(y));
        const ar=ranker(B);
        if(criticalCross){stats.prunedSplitChecks++;if(ar(all)<=a)throw Error("critical crossing safe")}
        for(const {Y,b,robust,survivingCritical,match} of punctures){
          const actual=ar(all&~Y);stats.punctureRankChecks++;
          if(robust){stats.robustEdgeChecks++;if(actual<=a)throw Error("robust edge safe")}
          if(survivingCritical&&actual<=a)throw Error("surviving critical witness safe");
          if(match){stats.robustMatchingChecks++;if(actual<=a)throw Error("robust matching safe")}
          if(actual<=a){
            const l0=(W&~Y),l1=(all&~Y)&~X;
            if(ar(l0)>a||ar(l1)>a)throw Error("uniform layer rank");
            if(coordinated)stats.safeCoordinated++;
            for(const T of subs(X)){let r=pc(T),N0=0,N1=0,ds=0;for(const x of bits(T)){N0|=color0[x];N1|=color1[x];ds+=pc(A[x]&~Y)}
              let req=Math.max(0,costs[r]-b-r);
              if(pc(N0&~Y)<req||pc(N1&~Y)<req||ds<2*req)throw Error("layer bound");
              stats.layerBounds++;
              if(coordinated){if((N0&N1)!==0||pc(O&~Y)<2*req)throw Error("coordinated bound");stats.coordinatedLayerBounds++}
            }
          }
          if(coordinated){const expected=Math.max(ar(W&~Y),ar((all&~Y)&~X));if(actual!==expected)throw Error("coordinated layer equivalence")}
        }
      }
    }
  }
  for(let n=1;n<=5;n++){const es=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)es.push([u,v]);for(let g=0;g<1<<es.length;g++){let A=graph(n,es.filter((_,j)=>(g>>j)&1));if(es.some(([u,v])=>(A[u]&(1<<v))&&(A[u]&A[v])))continue;inspect(A)}}
  for(let n of [6,7,8])inspect(graph(n,Array.from({length:n},(_,i)=>[i,(i+1)%n])));
  inspect(graph(6,[...Array(3).keys()].flatMap(u=>[3,4,5].map(v=>[u,v]))));
  return {stats,examples,passed:true,scope:"All labelled triangle-free graphs on one through five vertices, cycles of lengths 6–8, K3,3. Exact base and augmented rank via deletion recursion; actual minimum vertex-deletion costs; all independent split sets, edgewise signs and exterior punctures (cross edge cap 14)."};
}
console.log(JSON.stringify(audit(), null, 2));
