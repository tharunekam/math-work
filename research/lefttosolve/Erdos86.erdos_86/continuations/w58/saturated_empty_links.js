'use strict';

// A cube-independent replay of the saturated empty-link condition.
// A missing edge in direction i assigns every j in N(i) a detour direction
// r in N(i), with no loops or opposite arc pairs and no link edge jr.
// Such an orientation exists in an undirected graph precisely when every
// connected component contains a cycle: orient a cycle, then paths toward it.
function compatibleLink(n, mask) {
  const adjacency=Array.from({length:n},()=>new Set());
  let bit=0,edges=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++,bit++)if(mask&(1<<bit)){
    adjacency[i].add(j);
    adjacency[j].add(i);
    edges++;
  }
  if(adjacency.some(s=>s.size===0))return null;
  for(let i=0;i<n;i++){
    const seen=new Set();
    for(const j of adjacency[i]){
      if(seen.has(j))continue;
      const queue=[j]; seen.add(j);
      let twiceEdges=0;
      for(let k=0;k<queue.length;k++){
        const x=queue[k];
        for(const y of adjacency[i])if(x!==y&&!adjacency[x].has(y)){
          twiceEdges++;
          if(!seen.has(y)){seen.add(y);queue.push(y);}
        }
      }
      if(twiceEdges<2*queue.length)return null;
    }
  }
  return edges;
}

const dimensions=[];
for(let n=1;n<=6;n++){
  const masks=2**(n*(n-1)/2);
  const byEdges={};
  for(let mask=0;mask<masks;mask++){
    const edges=compatibleLink(n,mask);
    if(edges!==null)byEdges[edges]=(byEdges[edges]||0)+1;
  }
  if(Object.keys(byEdges).some(e=>Number(e)<9))throw Error('link with fewer than nine edges');
  dimensions.push({positiveDirectionVertices:n,examined:masks,compatibleLinksByEdgeCount:byEdges});
}
if(dimensions[5].compatibleLinksByEdgeCount[9]!==10)throw Error('nine-edge K3,3 labelled count');
for(let n=2;n<=9;n++){
  if(n>=6&&(n-4)**2>=n+18)throw Error('dimension threshold');
}
process.stdout.write(JSON.stringify({scope:'necessary local link condition and finite spectral threshold',
  dimensions,minimumEdges:9,nineEdgeLink:'K3,3',saturatedEmptyExcludedThrough:9,
  leanKernelChecked:false,unrestrictedRootVerified:false},null,2)+'\n');
