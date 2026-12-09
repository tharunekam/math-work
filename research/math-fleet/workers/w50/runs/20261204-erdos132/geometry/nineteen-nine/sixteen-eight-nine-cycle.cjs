'use strict';
const {turnWords,seeded,nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
function gradeTurns(cutoff,lo,hi,limit=5000,selectedWords=null){
 const selected=selectedWords?new Set(selectedWords):null;
 const n=9,table=nineQuartetTable(gram),angle=angleTest(n,cutoff,true),rows=[];
 let grade,edges,past=0;
 const census=turnWords(n,(ids,seed,word,pairs)=>{
  const ordinal=past++;if(ordinal<lo||ordinal>=hi||(selected&&!selected.has(word)))return {closed:true,root:'outside-shard'};
  if(!grade){edges=ids.map(i=>pairs[i]);const base=makeGrade(n,edges,cutoff,table,8,12);
   grade=arg=>{const g=base(arg);if(!g.ok)return g;const rule=angle(g.domains,g.circles);return rule?{ok:false,rule}:g;};}
  const r=grade({m:n,w:edges,seed});if(!r.ok)return {closed:true,root:r.rule};
  if(limit===0){rows.push({ordinal,word});return {closed:false};}
  const words=[],v=seeded(n,edges,grade,limit,r.domains,words);
  rows.push({ordinal,word,...v,completed:words.map(d=>d.map(x=>32-Math.clz32(x)).join(''))});return {closed:!v.frontier,root:'branch'};
 },true,8);return {cutoff,lo,hi,limit,census,rows};
}
module.exports={gradeTurns};
if(require.main===module)console.log(JSON.stringify(gradeTurns(...process.argv.slice(2).map(Number))));
