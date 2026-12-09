'use strict';
const {arbitraryPriority}=require('./primary-diameter-shell.cjs');
const {bounds}=require('./induced-diameter-gaps.cjs');
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {decide}=require('./branch-endpoints.cjs');
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {paletteWitnesses}=require('./palette-witnesses.cjs');
const {gram,makeDistanceInequalityTest,perimeter,testPrincipal,circlePtolemyCheck}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
function run(n,indices,limit=10000,settings={linear:true,gram:false}){
 const table=nineQuartetTable(gram),all=graphOrbits(n,8,n);
 const C={9:7,10:9,11:11,12:13}[n],entries=[];
 for(const i of indices){const edges=all[i];if(!edges||coverAtMost(edges,4)||!coverAtMost(edges,5))throw Error('wrong cover');
  const {ratio,step,matching}=bounds(edges),base=makeGrade(n,edges,7,table,8,12),lp=makeDistanceInequalityTest(ratio),
   principal=testPrincipal(step?perimeter(C,step):()=>false),cache=new Map(),pc=new Map(),pp=paletteWitnesses(n,8,[[8,7],[12,8]]);
  const grade=arg=>{let seed=arg.seed;for(;;){const r=base({...arg,seed});if(!r.ok)return r;
   const pr=pp(r.domains);if(!pr.ok)return pr;if(pr.changed){seed=r.domains;continue;}
   let why=circlePtolemyCheck(n,r.domains,r.circles,pc);
   if(!why&&settings.linear&&lp(n,r.domains))why='convex-length-inequalities';
   if(!why&&settings.gram)why=principal(n,r.domains,cache,gram);
   return why?{ok:false,rule:why}:r;}};
  entries.push({i,matching,ratio,step,...decide(n,edges,grade,limit,arbitraryPriority(n,edges))});
 }
 return {n,limit,settings,entries};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]),process.argv[3].split(',').map(Number),Number(process.argv[4]||10000),{linear:process.argv[5]!=='0',gram:process.argv[6]==='1'})));
