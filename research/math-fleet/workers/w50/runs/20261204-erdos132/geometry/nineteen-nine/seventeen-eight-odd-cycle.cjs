'use strict';
const {turnWords,seeded,nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');

function run(n=11){
 const data=[],table=nineQuartetTable(gram),angle=angleTest(n,7,true);let grade,edges;
 const turns=turnWords(n,(idx,seed,s,p)=>{
   if(!grade){edges=idx.map(e=>p[e]);const base=makeGrade(n,edges,7,table,9,13);
     grade=x=>{const r=base(x);if(!r.ok)return r;const rule=angle(r.domains,r.circles);return rule?{ok:false,rule}:r;};
   }
   const q=grade({m:n,w:edges,seed});if(!q.ok)return {closed:true,root:q.rule};
   const keep=[],rec=seeded(n,edges,grade,100000,q.domains,keep);
   data.push({s,...rec,words:keep.map(d=>d.map(x=>32-Math.clz32(x)).join(''))});
   return {closed:false};
 },true,8);
 return {turns,data};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]||11))));
