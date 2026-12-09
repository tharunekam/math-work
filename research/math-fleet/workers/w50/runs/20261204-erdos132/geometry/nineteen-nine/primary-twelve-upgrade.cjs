'use strict';
const {engine}=require('./primary-five-cover-shell.cjs');
/* A fresh necessary-condition filter can close old completed words and
   continue every pending subdomain. Rejected leaves of the original
   sound search stay rejected. A pinned source receipt identifies the prefix. */
function adopt(i,state,source){if(state.mode!=='gap'&&state.mode!=='mixed'||state.i!==i)throw Error('incompatible source');
 const p=engine(12,11,true,false,true,true,false,true).prepare(i);const words=[],review=[];
 for(const w of state.words){const q=p.grade({m:12,w:p.edges,seed:Array.from(w,c=>1<<Number(c))});review.push({word:w,rule:q.ok?null:q.rule});if(q.ok)words.push(w);else{state.leaves.complete--;state.leaves[q.rule]=(state.leaves[q.rule]||0)+1;}}
 if(!state.leaves.complete)delete state.leaves.complete;state.adoptedFrom={source,mode:state.mode,nodes:state.nodes,frontier:state.frontier,review};state.mode='five';state.words=words;state.frontier=state.pending.length+words.length;
 if(state.nodes+state.pending.length!==1+state.spawned||state.nodes!==state.expanded+Object.values(state.leaves).reduce((a,b)=>a+b,0))throw Error('conservation');return state;}
module.exports={adopt};
