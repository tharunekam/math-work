// Exact finite regression of the false-twin multiplicity formula.
// Independent algorithms: weighted original subset enumeration vs unweighted
// vertex-deletion recurrence on the explicitly constructed clone graph.
function audit() {
  const count=x=>{let k=0;for(;x;x&=x-1)k++;return k};
  const out={graphs:0,replacements:0,rankComparisons:0,oversizeWitnesses:0,rankOneWitnesses:0,edgeMultiplicityWitnesses:0,targetedGraphs:0,passed:true};
  const M=[0,2,5,8,13,17,22];
  function checkGraph(adj,targeted=false){
    const n=adj.length, full=(1<<n)-1;
    const inds=[];
    for(let I=0;I<=full;I++){
      let ok=true;
      for(let v=0;v<n;v++)if((I>>v&1)&&(adj[v]&I)){ok=false;break}
      if(ok)inds.push(I);
    }
    const a=Math.max(...inds.map(count));
    if(targeted)out.targetedGraphs++;else out.graphs++;
    function test(Y,w,kind){
      let labels=[], extra=0;
      for(let v=0;v<n;v++)if(!(Y>>v&1)){
        labels.push(v);for(let j=0;j<w[v];j++){labels.push(v);extra++}
      }
      const b=labels.length;
      if(b>28)throw Error('clone mask too large');
      const ca=labels.map(v=>labels.reduce((m,u,j)=>m|((adj[v]>>u&1)<<j),0));
      let weighted=-1, hit=-1, maxExtra=0;
      for(const I of inds)if(!(I&Y)){
        let c=0;
        for(let v=0;v<n;v++)if(I>>v&1)c+=w[v];
        const size=count(I);
        weighted=Math.max(weighted,size+c);
        maxExtra=Math.max(maxExtra,c);
        if(c>0)hit=Math.max(hit,size);
      }
      const memo=new Map([[0,0]]);
      function rank(S){
        if(memo.has(S))return memo.get(S);
        let x=S&-S,v=31-Math.clz32(x);
        let ans=Math.max(rank(S^x),1+rank((S^x)&~ca[v]));
        memo.set(S,ans);return ans;
      }
      const explicit=rank((1<<b)-1);
      if(explicit!==weighted)throw Error(JSON.stringify({n,Y,w,explicit,weighted}));
      out.replacements++;out.rankComparisons++;
      if(b>M[a]){
        if(weighted<=a||hit<a-maxExtra+1)throw Error('oversize rank witness');
        out.oversizeWitnesses++;
        if(maxExtra===1){if(hit!==a)throw Error('rank-one witness');out.rankOneWitnesses++}
        if(kind==='edge'){const t=Math.max(...w);if(hit<a-t+1)throw Error('edge multiplicity witness');out.edgeMultiplicityWitnesses++}
      }
    }
    // All disjoint unit-weight X,Y on all labelled graphs through five vertices.
    if(!targeted){
      for(let Y=0;Y<=full;Y++){
        const R=full^Y;
        for(let X=R;;X=(X-1)&R){
          test(Y,adj.map((_,v)=>X>>v&1),'unit');
          if(!X)break;
        }
      }
    }
    // All edge choices and all punctures for multiplicities 1,2,3.
    // On larger targeted graphs only punctures of size <= 2t are needed.
    for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(adj[u]>>v&1){
      const R=full^((1<<u)|(1<<v));
      for(let Y=R;;Y=(Y-1)&R){
        for(let t=1;t<=3;t++){
          if(!targeted||count(Y)<2*t)
            test(Y,adj.map((_,i)=>(i===u||i===v)?t:0),'edge');
        }
        if(!Y)break;
      }
    }
  }
  for(let n=0;n<=5;n++){
    const edges=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edges.push([u,v]);
    for(let m=0;m<(1<<edges.length);m++){
      const adj=Array(n).fill(0);let ok=true;
      for(let j=0;j<edges.length;j++)if(m>>j&1){
        const [u,v]=edges[j];if(adj[u]&adj[v]){ok=false;break}
        adj[u]|=1<<v;adj[v]|=1<<u;
      }
      if(ok)checkGraph(adj);
    }
  }
  // 8-vertex Wagner graph and 13-vertex Ramsey graph.
  for(const [n,steps] of [[8,[1,4]],[13,[1,5]]]){
    const adj=Array(n).fill(0);for(let v=0;v<n;v++)for(const s of steps){adj[v]|=1<<((v+s)%n);adj[v]|=1<<((v+n-s)%n)}
    for(let u=0;u<n;u++)for(let v=0;v<n;v++)if((adj[u]>>v&1)&&(adj[u]&adj[v]))throw Error('targeted triangle');
    checkGraph(adj,true);
  }
  return out;
}

console.log(JSON.stringify(audit(),null,2));
