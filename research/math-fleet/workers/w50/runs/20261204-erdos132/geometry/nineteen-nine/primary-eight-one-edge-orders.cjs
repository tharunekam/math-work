'use strict';
const {candidates,layout}=require('./primary-eight-one-outsider-edge.cjs');
const {setup}=require('./primary-eight-simultaneous-order.cjs');
function grade(i,stage,c){
 const {classify}=setup(),q=c.q,by=new Map(),counts={spokes:0,consistentWeights:0,ordered:0},rows=[],failed={};
 for(const o of stage.rows)if(o.c===1){const key=o.w.join('');if(!by.has(key))by.set(key,[]);by.get(key).push(o.H);}
 for(const I of c.records)for(const g of q.gaps)if(g<4)for(const u of q.patterns)if(!(u&~q.gapMask[g]))for(const v of q.patterns)if(!(v&~q.gapMask[g+4])){
  counts.spokes++;const P=[u,v,...I],w=Array.from({length:8},(_,j)=>P.filter(m=>m>>j&1).length);
  for(const H of by.get(w.join(''))||[]){counts.consistentWeights++;
   const r=classify(H,P,q,g);if(r.ok){counts.ordered++;rows.push({g,H,P});}else failed[r.reason]=(failed[r.reason]||0)+1;
  }
 }return {i,counts,failed,rows};
}
module.exports={grade};
if(require.main===module){const i=Number(process.argv[2]),A=require('./primary-eight-transversal-degrees.cjs'),B=require('./primary-eight-colored-forest.cjs'),db=A.table();
 console.log(JSON.stringify(grade(i,B.search(i,db,B.forestCatalog(db),A.solve(i,db)),candidates(i))));}
