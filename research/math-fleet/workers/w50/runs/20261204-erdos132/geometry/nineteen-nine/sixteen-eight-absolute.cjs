'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {gram,circlePtolemyCheck}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {arbitraryPriority}=require('./primary-diameter-shell.cjs');
const {decide}=require('./branch-endpoints.cjs');
const {bounds}=require('./induced-diameter-gaps.cjs');
const {tables,makeArcGrade}=require('./absolute-quartet-propagation.cjs');
function prepare(n,readTable){
 const all=graphOrbits(n,8,n),pre=nineQuartetTable(gram),tabs=new Map(),C={10:9,11:11}[n];if(!C)throw Error('unsupported order');
 function one(i,limit){
  const edges=all[i];if(!edges||!coverAtMost(edges,5)||coverAtMost(edges,4))throw Error('expected cover 5');const {step}=bounds(edges);
  if(!step)throw Error('upper gap has no strict certificate');const id=C+'-'+step;if(!tabs.has(id))tabs.set(id,tables(readTable(id)));
  const arc=makeArcGrade(n,tabs.get(id),4096),base=makeGrade(n,edges,7,pre,8,12),pc=new Map();
  function grade(arg){let seed=arg.seed;
   for(;;){const r=base({...arg,seed});if(!r.ok)return r;const q=arc(r.domains,r.circles);
    if(!q.ok)return q;if(q.changed){seed=r.domains;continue;}
    const why=circlePtolemyCheck(n,r.domains,r.circles,pc);return why?{ok:false,rule:why}:r;}}
  return {i,edges,chart:id,...decide(n,edges,grade,limit,arbitraryPriority(n,edges))};
 }return {all,one};
}
module.exports={prepare};
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),n=Number(process.argv[2]),
 p=prepare(n,id=>fs.readFileSync(path.join(__dirname,'absolute-ordinal',id+'.hex'),'utf8'));
 for(const s of process.argv[3].split(','))console.log(JSON.stringify(p.one(Number(s),Number(process.argv[4]||50000))));
}
