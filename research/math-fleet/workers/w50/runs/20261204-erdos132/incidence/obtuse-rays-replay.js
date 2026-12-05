// Exact scaled squared lengths. No floating point geometry or tolerance.
const sites = [[0,0], ...[0,1].flatMap(b=>Array.from({length:7},(_,i)=>[b,i+1]))];
const cosines = [[0,1],[-1,8],[-1,4],[-1,3],[-1,2],[-2,3],[-3,4],[-7,8],[-1,1]];
function distance(i,j,num,den) {
  const [b,r]=sites[i], [c,s]=sites[j];
  return b===c ? den*(r-s)**2 : den*(r*r+s*s)-2*num*r*s;
}
function audit(num,den) {
  const D=sites.map((_,i)=>sites.map((_,j)=>distance(i,j,num,den)));
  let pinned=0,subsets=0,edges=0,maxMultiplicityExcess=-Infinity,minRareExcess=Infinity;
  for (let i=0;i<sites.length;i++) {
    const seen=new Set();
    for(let j=0;j<sites.length;j++) if(sites[j][1]<=sites[i][1]) {
      if(seen.has(D[i][j])) throw Error("pin collision");
      seen.add(D[i][j]); pinned++;
    }
  }
  for(let m=1;m<(1<<sites.length);m++) {
    const ids=sites.map((_,i)=>i).filter(i=>(m>>i)&1), n=ids.length;
    const counts=new Map();
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      const d=D[ids[i]][ids[j]];
      if(d<=0)throw Error("coincident sites");
      counts.set(d,(counts.get(d)||0)+1);edges++;
    }
    const rare=[...counts.values()].filter(v=>v<=n).length;
    if(rare!==counts.size||rare<n-1)throw Error("rare theorem failure");
    for(const v of counts.values())maxMultiplicityExcess=Math.max(maxMultiplicityExcess,v-(n-1));
    minRareExcess=Math.min(minRareExcess,rare-(n-1));subsets++;
  }
  return {cosine:[num,den],pinnedComparisons:pinned,subsets,edges,maxMultiplicityExcessOverNMinusOne:maxMultiplicityExcess,minRareExcess};
}
const results=cosines.map(([a,b])=>audit(a,b));
// Acute angle positive control: radius-3 pin on one ray has equal
// distance to radii 1 and 2 on the other ray, squared length 7.
const i=sites.findIndex(([b,r])=>b===0&&r===3),
      j=sites.findIndex(([b,r])=>b===1&&r===1),
      k=sites.findIndex(([b,r])=>b===1&&r===2);
const control=[distance(i,j,1,2),distance(i,k,1,2)];
if(control[0]!==14||control[1]!==14)throw Error("positive control failure");
const result={sites,results,acutePinCollision:{cosine:[1,2],radii:[3,1,2],scaledSquaredDistances:control},totals:{subsets:results.reduce((a,x)=>a+x.subsets,0),edges:results.reduce((a,x)=>a+x.edges,0),pinnedComparisons:results.reduce((a,x)=>a+x.pinnedComparisons,0)}};
console.log(JSON.stringify(result,null,2));
