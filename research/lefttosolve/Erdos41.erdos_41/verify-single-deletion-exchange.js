"use strict";
const A=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826];
const triples=new Set();
for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
  const v=A[i]+A[j]+A[k];
  if(triples.has(v)) throw Error("unsigned B3 collision");
  triples.add(v);
}
function pairs(sites){
  const out=new Map();
  for(let i=0;i<sites.length;i++)for(let j=i;j<sites.length;j++){
    const k=sites[i]+sites[j];
    if(out.has(k)) throw Error("unsigned B2 collision");
    out.set(k,[sites[i],sites[j]]);
  }
  return out;
}
function addable(sites,x){
  const s=pairs(sites);
  return !sites.includes(x) && !s.has(2*x) && sites.every(a=>!s.has(x+a));
}
let candidates=0,safe=0,midpoints=0,greedyTotal=0,largest=0;
for(const a of A){
  const kept=A.filter(z=>z!==a), old=pairs(kept), choices=[], seen=new Set();
  for(const b of kept){
    const endpoints=new Set();
    for(const c of kept){
      const x=b+c-a;
      if(x<0 || A.includes(x))continue;
      const mid=old.get(2*x);
      if(mid)for(const t of mid){
        if(endpoints.has(t))throw Error("matching failure");
        endpoints.add(t);
      }
      if(b>c)continue;
      if(seen.has(x))throw Error("repeated candidate");
      seen.add(x);++candidates;
      const ok=addable(kept,x);
      if(ok===Boolean(mid))throw Error("incorrect old obstruction classification");
      if(ok){++safe;choices.push(x);}else ++midpoints;
    }
  }
  let added=0;const augmented=[...kept];
  for(const x of choices.sort((u,v)=>u-v))if(addable(augmented,x)){augmented.push(x);++added;}
  pairs(augmented);greedyTotal+=added;largest=Math.max(largest,added);
}
console.log(JSON.stringify({anchors:A.length,ordinaryTriples:triples.size,candidates,safe,midpoints,greedyTotal,largest}));
