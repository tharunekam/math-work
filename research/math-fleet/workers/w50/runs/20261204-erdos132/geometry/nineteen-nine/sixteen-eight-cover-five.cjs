'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {paletteWitnesses}=require('./palette-witnesses.cjs');
const {gram,branch,circlePtolemyCheck,testPrincipal}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
function run(n,part=0,parts=1,limit=20000,gramSpan=false,graphs=null){
 const all=graphs||graphOrbits(n,8,n).map((edges,i)=>({edges,i}));
 const chosen=all.filter(({edges})=>!coverAtMost(edges,4)&&coverAtMost(edges,5));
 const table=nineQuartetTable(gram),extra=paletteWitnesses(n,8,[[8,7],[12,8]]),ptolemy=new Map(),gramCache=new Map(),principal=testPrincipal(()=>false);
 const index=(a,b)=>a*(2*n-a-1)/2+b-a-1,rows=[];
 for(let j=part;j<chosen.length;j+=parts){
  const {i,edges}=chosen[j],base=makeGrade(n,edges,7,table,8,12);
  function grade(arg){
   let seed=arg.seed;
   for(;;){const r=base({...arg,w:edges,seed});if(!r.ok)return r;
    const w=extra(r.domains);if(!w.ok)return w;if(w.changed){seed=r.domains;continue;}
    const why=circlePtolemyCheck(n,r.domains,r.circles,ptolemy)||(gramSpan&&principal(n,r.domains,gramCache,gram));
    return why?{ok:false,rule:why}:r;
   }
  }
  const root=grade({m:n});if(!root.ok){rows.push({i,nodes:0,front:0,closed:true,terms:{[root.rule]:1}});continue;}
  const w=edges.map(([a,b])=>index(a,b));
  rows.push({i,...branch(n,{g:{w},domains:root.domains},limit,grade,()=>null,gram,gramCache)});
 }
 return {n,part,parts,limit,gramSpan,rows};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(...process.argv.slice(2).map(Number))));
