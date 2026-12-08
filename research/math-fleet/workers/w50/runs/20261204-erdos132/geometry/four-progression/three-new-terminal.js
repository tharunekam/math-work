'use strict';
const F=require('./three-new-seeds.js'),R=require('./three-new-rational.js');
function grown(graph,budget){
 const out=new Map();
 function visit(S,pool,C){
  if(S.length>=9){const id=[...C].sort().join('|');if(!out.has(id)||S.length>out.get(id).count)out.set(id,{extra:[...C].sort(),count:S.length});}
  for(let i=0;i<pool.length&&S.length+pool.length-i>=9;i++){
   const v=pool[i],c=new Set(C);for(const w of S){const e=graph[v][w];if(e!==null)c.add(e);}
   if(c.size>budget)continue;
   const next=pool.slice(i+1).filter(w=>{const h=new Set(c);for(const j of [...S,v]){const e=graph[j][w];if(e!==null)h.add(e);}return h.size<=budget;});
   visit([...S,v],next,c);
  }
 }
 visit([],graph.map((_,i)=>i),new Set());return [...out.values()];
}
function reduce(P){
 for(const p of P){
  const q=p.t,d=q[1],s=F.seedCharts()[p.i],g=F.profiles(s,R.physicalRows(s),q),r=R.gather(g,p),K=[...g.K,...p.extra];
  const distinct=grown(R.rationalGraph(r,K,q),8-K.length);
  p.colors=distinct.map(v=>({size:v.count,L:[...K.map(z=>String(BigInt(z)*BigInt(96*d))),...v.extra].sort()}));
 }
 return P;
}
module.exports={grown,reduce};