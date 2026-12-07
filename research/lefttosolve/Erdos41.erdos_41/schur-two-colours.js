"use strict";
const n=5, allEdges=[];
for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)allEdges.push([i,j]);
const bit=(i,j)=>1<<allEdges.findIndex(([a,b])=>a===i&&b===j);
const triangles=[];
for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)for(let k=j+1;k<n;++k)
  triangles.push(bit(i,j)|bit(i,k)|bit(j,k));
const free=m=>triangles.every(t=>(m&t)!==t);
const masks=Array.from({length:1<<allEdges.length},(_,i)=>i).filter(free);
const maximal=masks.filter(m=>allEdges.every((_,i)=>(m&(1<<i))||!free(m|(1<<i))));
const base=128n**3n, source=Array.from({length:n},(_,i)=>base**BigInt(i));
let graphs=0,tripleCount=0,patterns=0;
for(const a of maximal)for(const b of maximal) {
  const row=[...source], choices=[a,b];
  for(let j=0;j<2;++j)for(let e=0;e<allEdges.length;++e) {
    if(!(choices[j]&(1<<e)))continue;
    const [l,h]=allEdges[e], w=128n**BigInt(j+1)*(source[h]-source[l]);
    const f=base**BigInt(n+j*allEdges.length+e);
    row.push(f,f+3n*w,f+11n*w);
  }
  const sums=new Set(),diffs=new Set();
  for(let i=0;i<row.length;++i) {
    for(let j=0;j<i;++j)diffs.add(row[i]-row[j]);
    for(let j=0;j<=i;++j)for(let k=0;k<=j;++k) {
      const s=row[i]+row[j]+row[k];if(sums.has(s))throw Error("sum collision");
      sums.add(s); ++tripleCount;
    }
  }
  for(let j=0;j<2;++j)for(let e=0;e<allEdges.length;++e) {
    const [l,h]=allEdges[e], d=128n**BigInt(j+1)*(source[h]-source[l]);
    if([3n,8n,11n].every(t=>diffs.has(t*d))!==Boolean(choices[j]&(1<<e)))
      throw Error("wrong coloured edge");
    ++patterns;
  }
  ++graphs;
}
console.log(JSON.stringify({n,triangleFree:masks.length,maximal:maximal.length,
  maximalPairs:graphs,dominatedPairs:masks.length**2,tripleCount,patterns}));
