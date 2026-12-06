function audit() {
  const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
  function rank(adj) {
    const n=adj.length,memo=new Int8Array(1<<n).fill(-1);memo[0]=0;
    function go(s){if(memo[s]>=0)return memo[s];const b=s&-s,i=31-Math.clz32(b),r=s^b;return memo[s]=Math.max(go(r),1+go(r&~adj[i]));}
    return go((1<<n)-1);
  }
  function dim(vs,m){const b=Array(m).fill(0);let d=0;for(let v of vs){for(let i=m-1;i>=0&&v;i--){if(!(v&(1<<i)))continue;if(b[i])v^=b[i];else{b[i]=v;d++;break}}}return d}
  function selector(fam,i=0,span=new Map([[0,0]])){
    if(i===fam.length)return true;
    for(const v of fam[i]){
      if(!v)continue;
      if(span.has(v)){if(span.get(v)===1&&selector(fam,i+1,span))return true;continue}
      const next=new Map(span);
      for(const [x,b] of span)next.set(x^v,b^1);
      if(selector(fam,i+1,next))return true;
    }return false;
  }
  const out={graphs:0,splitInstances:0,internalSplitEdgeInstances:0,puncturedInstances:0,rankComparisons:0,cycleSpaces:0,compressedSpaces:0,selectorComparisons:0,dimensionSubfamilies:0,coverCounts:0,strictQuotientCountRejects:0,dimensionFailureButSafe:0,commonKernelNontrivial:0,passed:true};
  const assert=(b,s)=>{if(!b)throw Error(s)};
  for(let n=1;n<=5;n++){
    const all=(1<<n)-1,edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    for(let g=0;g<(1<<edges.length);g++){
      const adj=Array(n).fill(0),es=[];
      edges.forEach(([u,v],i)=>{if(g&(1<<i)){adj[u]|=1<<v;adj[v]|=1<<u;es.push([u,v])}});
      if(es.some(([u,v])=>adj[u]&adj[v]))continue;
      out.graphs++;const a=rank(adj);
      const indep=s=>{for(let i=0;i<n;i++)if((s&(1<<i))&&(adj[i]&s))return false;return true};
      for(let X=1;X<=all;X++)for(let Y=0;Y<=all;Y++){
        if((X&Y)|| (Y&&(n===5||pop(Y)>1)))continue;
        out.splitInstances++;if(Y)out.puncturedInstances++;if(es.some(([u,v])=>(X&(1<<u))&&(X&(1<<v))))out.internalSplitEdgeInstances++;
        const live=all^Y,E=es.filter(([u,v])=>((live&(1<<u))&&(live&(1<<v)))&&(X&((1<<u)|(1<<v))));
        const m=E.length,range=1<<m,cycles=[];
        // Enumerate all even-degree vectors in the globally rooted multigraph.
        for(let z=0;z<range;z++){
          let odd=0;E.forEach(([u,v],i)=>{if(z&(1<<i))odd^=(1<<u)|(1<<v)});
          if(!(odd&X))cycles.push(z);
        }
        const fam=[];
        for(let W=0;W<=all;W++){
          if((W&Y)||pop(W)!==a+1||!indep(W&~X))continue;
          let mask=0;E.forEach(([u,v],i)=>{if((W&(1<<u))&&(W&(1<<v)))mask|=1<<i});
          const C=cycles.filter(z=>(z&~mask)===0);
          assert(C.length===(1<<dim(C,m)),"cycle subspace size");
          fam.push(C);out.cycleSpaces++;
        }
        const uniq=[...new Map(fam.map(C=>[C.join(","),C])).values()];
        const F=uniq.filter(C=>!uniq.some(D=>D.length<C.length&&D.every(z=>C.includes(z))));
        out.compressedSpaces+=F.length;
        const d=dim(F.flat(),m);if(d<m)out.commonKernelNontrivial++;
        const copies=[];for(let i=0;i<n;i++)if(live&(1<<i)){copies.push([i,0]);if(X&(1<<i))copies.push([i,1])}
        const pairs=[];for(let i=0;i<copies.length;i++)for(let j=i+1;j<copies.length;j++){
          const [u,b]=copies[i],[v,c]=copies[j];if(u===v){pairs.push([i,j,-1,0]);continue}
          if(!(adj[u]&(1<<v)))continue;
          const e=E.findIndex(([r,s])=>(r===u&&s===v)||(r===v&&s===u));
          pairs.push([i,j,e,b^c]);
        }
        const isUnsafe=(t,family)=>family.some(C=>C.every(z=>pop(z&t)%2===0));
        let unsafe=0;const patterns=new Set();
        for(let t=0;t<range;t++){
          const actual=Array(copies.length).fill(0);
          for(const [i,j,e,b] of pairs){if(e<0||b!==((t>>e)&1)){actual[i]|=1<<j;actual[j]|=1<<i}}
          const r=rank(actual)>a,orig=isUnsafe(t,fam),compressed=isUnsafe(t,F);
          assert(r===orig&&orig===compressed,`rank mismatch ${n},${g},${X},${Y},${t}`);
          if(r)unsafe++;out.rankComparisons++;
          // A coset key is the functional restricted to the entire common span.
          patterns.add(F.flat().map(z=>pop(z&t)%2).join(""));
        }
        assert(patterns.size===(1<<d),"common kernel quotient size");
        const safe=unsafe<range;
        assert(selector(F)===safe,"odd dependency selector equivalence");out.selectorComparisons++;
        let rado=true;
        for(let J=1;J<(1<<F.length);J++){
          const vs=F.flatMap((C,i)=>J&(1<<i)?C:[]);
          if(dim(vs,m)<pop(J))rado=false;
          out.dimensionSubfamilies++;
        }
        assert(!rado||safe,"linear representative certificate false positive");
        if(!rado&&safe)out.dimensionFailureButSafe++;
        if(d>0){
          const rr=F.map(C=>dim(C,m)),small=rr.reduce((s,r)=>s+(1<<(d-r))-1,0),big=rr.reduce((s,r)=>s+(1<<(m-r))-1,0);
          if(!safe)assert(small>=(1<<d)-1,"quotient count false negative");
          if(big>=(1<<m)-1&&small<(1<<d)-1)out.strictQuotientCountRejects++;
          out.coverCounts++;
        }
      }
    }
  }
  // Abstract strict example: five distinct dimension-two subspaces of F2^3, padded to four coordinates.
  const planes=[];for(let t=1;t<8;t++)planes.push(Array.from({length:8},(_,z)=>z).filter(z=>pop(z&t)%2===0));
  const F=planes.slice(0,5),d=dim(F.flat(),4);
  const small=F.reduce((s,C)=>s+(1<<(d-dim(C,4)))-1,0),big=F.reduce((s,C)=>s+(1<<(4-dim(C,4)))-1,0);
  assert(d===3&&small===5&&big===15,"strict example");
  assert(selector(F),"strict example safe");
  assert(selector([[0,1],[0,2],[0,4],[0,7]]),"even relation example");
  assert(!selector([[0,1],[0,2],[0,3]]),"odd relation example");
  out.abstractExamples={quotientDimension:d,quotientCount:small,rawCount:big,evenRelationSafe:true,oddRelationUnsafe:true};
  return out;
}
console.log(JSON.stringify(audit(), null, 2));
