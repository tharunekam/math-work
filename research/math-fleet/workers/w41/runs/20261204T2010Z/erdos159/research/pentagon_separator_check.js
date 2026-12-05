"use strict";
// Run with node pentagon_separator_check.js. All small-graph counts are exact.
const countBits = x => { let n=0; for (;x;x&=x-1) ++n; return n; };
function combinations(n,k) {
  const out=[];
  for(let mask=0; mask<2**n; ++mask) if(countBits(mask)===k)out.push(mask);
  return out;
}
function components(adj,remaining) {
  const result=[];
  while (remaining) {
    let seen=remaining&-remaining, boundary=seen;
    while(boundary) {
      const bit=boundary&-boundary, v=31-Math.clz32(bit);
      boundary^=bit;
      const extra=adj[v]&remaining&~seen;
      seen|=extra; boundary|=extra;
    }
    result.push(seen); remaining&=~seen;
  }
  return result;
}
function verifySmall() {
  const stats={graphs:0, nonadjacentPairs:0, separators:0, crossingPentagons:0,
    inheritedLoadChecks:0, strictCrossings:0};
  for(let n=0;n<=6;++n) {
    const all=2**n-1, five=combinations(n,5), pairs=[];
    for(let x=0;x<n;++x)for(let y=x+1;y<n;++y)pairs.push([x,y]);
    for(let graph=0;graph<2**pairs.length;++graph) {
      const adj=Array(n).fill(0);
      for(let i=0;i<pairs.length;++i)if(graph>>i&1){
        const [x,y]=pairs[i];adj[x]|=1<<y;adj[y]|=1<<x;
      }
      if(pairs.some(([x,y])=>countBits(adj[x]&adj[y])>1))continue;
      ++stats.graphs;
      const deg=adj.map(countBits),delta=Math.max(0,...deg);
      const pentagons=five.filter(C=>adj.every((nb,x)=>!(C>>x&1)||countBits(nb&C)===2));
      for(const [x,y] of pairs) {
        const pair=(1<<x)|(1<<y), through=pentagons.filter(C=>(C&pair)===pair);
        if(!(adj[x]>>y&1)){
          ++stats.nonadjacentPairs;
          if(through.length>Math.min(deg[x],deg[y]))throw Error("nonadjacent codegree");
        }else{
          for(let z=0;z<n;++z)if(z!==x&&z!==y) {
            const loss=through.filter(C=>C>>z&1).length;
            if(loss>delta)throw Error("single vertex loss");
            ++stats.inheritedLoadChecks;
          }
        }
      }
      for(let S=0;S<=all;++S) {
        const cc=components(adj,all^S);
        if(cc.length<2)continue;
        // Put the first component in A, giving each unordered split once.
        for(let pick=1;pick<(1<<cc.length)-1;pick+=2) {
          let A=0;for(let j=0;j<cc.length;++j)if(pick>>j&1)A|=cc[j];
          const B=all&~(S|A);
          const crossing=pentagons.filter(C=>(C&A)&&(C&B));
          const nonedges=pairs.filter(([x,y])=>(S>>x&1)&&(S>>y&1)&&!(adj[x]>>y&1));
          if(crossing.length>nonedges.length*delta)throw Error("separator bound");
          for(const C of crossing)if(!nonedges.some(([x,y])=>(C>>x&1)&&(C>>y&1)))
            throw Error("missing charged pair");
          ++stats.separators;stats.crossingPentagons+=crossing.length;
          if(crossing.length)++stats.strictCrossings;
        }
      }
    }
  }
  if(!stats.strictCrossings)throw Error("no actual crossing observed");
  return stats;
}
function projectiveCheck(q) {
  const mod=x=>(x%q+q)%q;
  const cross=(a,b)=>[mod(a[1]*b[2]-a[2]*b[1]),mod(a[2]*b[0]-a[0]*b[2]),mod(a[0]*b[1]-a[1]*b[0])];
  const dot=(a,b)=>mod(a[0]*b[0]+a[1]*b[1]+a[2]*b[2]);
  const equal=(a,b)=>cross(a,b).every(t=>t===0);
  const zero=a=>a.every(t=>t===0);
  const adj=(a,b)=>dot(a,b)===0&&!equal(a,b);
  const points=[];
  for(let x=0;x<q;++x)for(let y=0;y<q;++y)points.push([1,x,y]);
  for(let x=0;x<q;++x)points.push([0,1,x]);points.push([0,0,1]);
  let t=0;while(t<q&&mod(t*t+1)!==0)++t;
  const representatives=[[[1,0,0],[0,1,0]]];
  if(t<q)representatives.push([[1,t,0],[0,0,1]]);
  const loads=[];
  for(const [u,v] of representatives) {
    const c=cross(u,v);
    if(!adj(u,v))throw Error("invalid pole edge");
    let load=0;
    for(const x of points) {
      const outside=!!(dot(x,u)&&dot(x,v)&&dot(x,c));
      const a=cross(u,x), b=cross(v,x);
      const cycle=[u,v,b,x,a];
      const distinct=!zero(a)&&!zero(b)&&cycle.every((z,i)=>cycle.slice(i+1).every(w=>!equal(z,w)));
      const isOpp=distinct&&cycle.every((z,i)=>adj(z,cycle[(i+1)%5]));
      if(outside!==isOpp)throw Error("opposite set differs from excluded lines");
      if(isOpp)++load;
    }
    if(load<points.length-3*(q+1))throw Error("minimum load bound");
    loads.push(load);
  }
  return {q,vertices:points.length,representativeLoads:loads,allEdgeLowerBound:points.length-3*(q+1)};
}
const small=verifySmall();
const examples=[3,5,521].map(projectiveCheck);
const big=examples[2], k=2, maxDegree=2*(big.q+1);
if(big.allEdgeLowerBound<128*k*maxDegree)throw Error("large example misses threshold");
console.log(JSON.stringify({small,examples,twoCopiesGluedAtOneVertex:{vertices:2*big.vertices-1,
  maxDegreeUpperBound:maxDegree,loadLowerBound:big.allEdgeLowerBound,k,requiredLoad:128*k*maxDegree}},null,2));
