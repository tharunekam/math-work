'use strict';
const A=require('./low-fresh.js'),T=require('./three-new-hosts.js'),G=require('./four-new-charts.js'),P=require('./four-new-point-hosts.js'),L=require('./four-new-lines.js'),E=require('./four-new-pair-graph.js');
function run(){
 const strata=G.strata(),points=strata.filter(c=>c.length===3),lines=strata.filter(c=>c.length===2);
 if(points.length+lines.length!==strata.length)throw Error('unresolved positive-dimensional plane');
 const initial=P.gradePoints(points),cut=new Map(),curves=[],extra=new Map(),fixed=[];
 for(const C of lines){
  const m=L.generic(C),q=E.signedCandidates(C);
  for(const t of m.roots){const e=G.c(-t[0]);e[m.free]=t[1];const p=G.chart([...C,e]);if(G.admissible(p))cut.set(G.key(p),p);}
  if(q.relaxedGeneric){
   const k=m.K.filter(([a,b])=>!b).map(([a])=>a/m.D);if(k.length!==7||k.some(n=>!Number.isInteger(n)))throw Error('unexpected generic edge host');
   const z=T.terminal(k);if(z.big)throw Error('unresolved generic configuration');fixed.push(k.sort((a,b)=>a-b));
  }else{
   for(const h of q.bad){if(h.length!==2)throw Error('unresolved irrational root');const e=G.c(h[0]);e[m.free]=h[1];const p=G.chart([...C,e]);if(G.admissible(p))extra.set(G.key(p),p);}
  }
  curves.push({C,spokeCuts:m.roots.length,unsigned:m.rows.length,pairFactors:q.counts,free:q.relaxedGeneric,additional:q.bad.length});
 }
 const cutHosts=P.gradePoints([...cut.values()]),extraHosts=P.gradePoints([...extra.values()]);
 if([initial,cutHosts,extraHosts].some(r=>r.big.length))throw Error('four-fresh large host remains');
 return {templates:G.templates().length,linear:lines.length,isolated:points.length,initial,cutCount:cut.size,cutHosts,extraCount:extra.size,extraHosts,fixed,curves};
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
module.exports={run};