'use strict';
const {candidates}=require('./primary-eight-one-outsider-edge.cjs');
const {grade}=require('./primary-eight-one-edge-orders.cjs');
const {table,solve}=require('./primary-eight-transversal-degrees.cjs');
const {search,forestCatalog}=require('./primary-eight-colored-forest.cjs');
const {graphOrbits}=require('./diameter-blocks.cjs');
const {setup:makeOrders}=require('./primary-eight-simultaneous-order.cjs');
const {setup:makeRankCheck}=require('./primary-eight-convex-propagation.cjs');

function profile(dom){const counts={};for(let s of dom){let w=0;for(;s;s&=s-1)w++;counts[w]=(counts[w]||0)+1;}return counts;}
function check(i,rows,q){
 const D=graphOrbits(8,9,11)[i],generate=makeOrders(),records=[];
 for(const {g,H,P}of rows){const L=[[8,9]],rim=[];
  for(let j=0;j<q.H.length;j++)if(H>>j&1){const e=q.H[j];L.push([31-Math.clz32(e&-e),31-Math.clz32(e)]);}
  P.forEach((mask,k)=>{for(let a=0;a<8;a++)if(mask>>a&1)L.push([a,k+8]);});
  for(let a=0;a<8;a++){rim.push(a);if(a===g)rim.push(8);if(a===(g+4)%8)rim.push(9);}
  const mk=makeRankCheck(19,D,L),fail={};let attempts=0,first=null;
  const t=generate.classify(H,P,q,g,[[0,1]],{ranks:D,terminal:(r,orders,known)=>{
   attempts++;const z=mk(orders,rim,known)(r.dom);
   if(!z.ok){fail[z.rule]=(fail[z.rule]||0)+1;return false;}
   first={before:profile(r.dom),after:profile(z.dom),events:z.reasons};
   return true;
  }});
  records.push({g,H,P,consistent:t.ok,attempts,fail,first});
 }
 return records;
}
function run(i){
 const db=table(),c=candidates(i),s=search(i,db,forestCatalog(db),solve(i,db)),models=grade(i,s,c);
 return {i,counts:models.counts,records:check(i,models.rows,c.q)};
}
module.exports={check,run};
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]))));
