'use strict';
function connectedPriority(n,edges){
 const neighbors=Array.from({length:n},()=>new Set());
 for(const[a,b]of edges){neighbors[a].add(b);neighbors[b].add(a);}
 const vertices=[],chosen=new Set();
 while(vertices.length<n){
  const candidates=Array.from({length:n},(_,i)=>i).filter(i=>!chosen.has(i));
  candidates.sort((a,b)=>{
   const hit=x=>[...neighbors[x]].filter(v=>chosen.has(v)).length;
   return hit(b)-hit(a)||neighbors[b].size-neighbors[a].size||a-b;
  });
  const v=candidates[0];vertices.push(v);chosen.add(v);
 }
 const rank=Array(n);vertices.forEach((v,j)=>{rank[v]=j;});
 const result=[];let e=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)result.push({e:e++,score:Math.max(rank[a],rank[b])*n+Math.min(rank[a],rank[b])});
 return result.sort((a,b)=>a.score-b.score).map(v=>v.e);
}
module.exports={connectedPriority};
