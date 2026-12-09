'use strict';
const {coverAtMost}=require('./diameter-blocks.cjs');
const engines={connected:()=>require('./primary-five-cover-shell.cjs'),vector:()=>require('./primary-five-cover-shell.cjs'),five:()=>require('./primary-five-cover-shell.cjs'),matching:()=>require('./primary-five-cover-shell.cjs'),midpoint:()=>require('./primary-five-cover-shell.cjs'),gap:()=>require('./primary-gap-shell.cjs'),mixed:()=>require('./primary-mixed-rank-shell.cjs')};
function initialize(mode='gap'){if(!engines[mode])throw Error('unknown resumable mode');const n=12,g=engines[mode]().engine(n,11,true,false,true,true,false,true,['matching','midpoint','vector','connected'].includes(mode),['midpoint','vector','connected'].includes(mode),mode==='vector',mode==='connected'),eligible=g.graphs.map((e,i)=>coverAtMost(e,(['five','matching','midpoint','vector','connected'].includes(mode))?4:3)?-1:i).filter(i=>i>=0);if(eligible.length!==((['five','matching','midpoint','vector','connected'].includes(mode))?340:671))throw Error('incomplete universe');
 function solver(i){if(!eligible.includes(i))throw Error('ineligible orbit');const {edges,grade,order}=g.prepare(i);
  function initial(){return {i,mode,diameters:edges.length,nodes:0,expanded:0,spawned:0,frontier:1,pending:[null],leaves:{},words:[]};}
  function advance(state,limit){if(state.i!==i||state.mode!==mode||state.diameters!==edges.length||!(limit>0))throw Error('mismatched checkpoint or limit');
   const stop=state.nodes+limit,leaf=k=>state.leaves[k]=(state.leaves[k]||0)+1;while(state.pending.length&&state.nodes<stop){
    const seed=state.pending.pop();state.nodes++;const q=grade({m:n,w:edges,seed});if(!q.ok){leaf(q.rule);continue;}
    const d=q.domains;let best=-1,width=99;for(const j of order){const mask=d[j];if(mask&(mask-1)){let k=0;for(let x=mask;x;x&=x-1)k++;if(k<width){best=j;width=k;}}}
    if(best<0){leaf('complete');state.words.push(d.map(v=>31-Math.clz32(v)).join(''));continue;}
    state.expanded++;let mask=d[best];for(;mask;){const bit=1<<(31-Math.clz32(mask)),v=d.slice();v[best]=bit;state.pending.push(v);state.spawned++;mask^=bit;}
   }state.frontier=state.pending.length+state.words.length;
   if(state.nodes+state.pending.length!==1+state.spawned||state.nodes!==state.expanded+Object.values(state.leaves).reduce((a,b)=>a+b,0)||state.words.length!==(state.leaves.complete||0))throw Error('search conservation failed');
   return state;}
  return {initial,advance};}
 return {eligible,solver};}
module.exports={initialize};
if(require.main===module){const fs=require('node:fs'),[id,budget,file,mode='gap']=process.argv.slice(2),g=initialize(mode).solver(+id),s=fs.existsSync(file)?JSON.parse(fs.readFileSync(file,'utf8')):g.initial();g.advance(s,+budget);fs.writeFileSync(file+'.tmp',JSON.stringify(s));fs.renameSync(file+'.tmp',file);console.log(JSON.stringify([s.i,s.nodes,s.frontier,s.words.length]));}
