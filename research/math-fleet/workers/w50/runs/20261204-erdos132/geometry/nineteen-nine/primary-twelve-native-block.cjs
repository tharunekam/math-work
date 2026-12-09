'use strict';
const fs=require('node:fs');
const path=require('node:path');
const crypto=require('node:crypto');
const {initialize}=require('./primary-twelve-resumable.cjs');

function digest(content){return crypto.createHash('sha256').update(content).digest('hex');}
function writeJSON(file,value){
 const content=JSON.stringify(value)+'\n';
 fs.writeFileSync(file+'.tmp',content);
 fs.renameSync(file+'.tmp',file);
 return {content,sha256:digest(content)};
}
function run(indices,directory,budget){
 const engine=initialize('midpoint'),rows=[],files=[];
 const journalPath=path.join(directory,'journal.json');
 const priorJournal=fs.existsSync(journalPath)?fs.readFileSync(journalPath,'utf8'):null;
 const journal=priorJournal?JSON.parse(priorJournal):{
  source:process.env.GITHUB_SHA,node:process.version,run:process.env.GITHUB_RUN_ID,
  attempt:process.env.GITHUB_RUN_ATTEMPT,shard:process.env.SHARD,blocks:[]
 };
 if(journal.source!==process.env.GITHUB_SHA)throw Error('source changed within native continuation');
 const started=Date.now(),offset=journal.blocks.length%indices.length;
 const ordered=indices.slice(offset).concat(indices.slice(0,offset));
 for(const index of ordered){
  const name='primary-twelve-checkpoint-midpoint-'+index+'.json';
  const file=path.join(directory,name),prior=fs.existsSync(file)?fs.readFileSync(file,'utf8'):null;
  const solver=engine.solver(index),state=prior?JSON.parse(prior):solver.initial();
  const before=state.nodes;
  if(state.i!==index || state.mode!=='midpoint' || !Array.isArray(state.pending))throw Error('invalid input checkpoint');
  if(state.nodes+state.pending.length!==1+state.spawned || state.nodes!==state.expanded+Object.values(state.leaves).reduce((a,b)=>a+b,0) || state.words.length!==(state.leaves.complete||0))throw Error('input checkpoint conservation failed');
  const target=state.nodes+budget;
  while(state.pending.length&&state.nodes<target&&Date.now()-started<720000){
   solver.advance(state,Math.min(250,target-state.nodes));
  }
  const saved=writeJSON(file,state);
  files.push({name,before:prior?digest(prior):null,after:saved.sha256});
  rows.push({i:index,before,nodes:state.nodes,frontier:state.frontier,pending:state.pending.length,words:state.words.length});
 }
 const block={source:process.env.GITHUB_SHA,command:'node primary-twelve-native-block.cjs '+indices.join(',')+' '+directory+' '+budget,
  timestamp:new Date().toISOString(),rows,complete:rows.every(row=>!row.pending),exitStatus:0};
 journal.blocks.push(block);
 const saved=writeJSON(journalPath,journal);
 const journalName='primary-twelve-native/run-'+process.env.GITHUB_RUN_ID+'-attempt-'+process.env.GITHUB_RUN_ATTEMPT+'-shard-'+process.env.SHARD+'.json';
 files.push({name:journalName,local:'journal.json',before:priorJournal?digest(priorJournal):null,after:saved.sha256});
 writeJSON(path.join(directory,'publish.json'),{source:process.env.GITHUB_SHA,files});
 writeJSON(path.join(directory,'block.json'),block);
 console.log(JSON.stringify(block));
 return block;
}
module.exports={run};
if(require.main===module){
 const [list,directory,budget='2500']=process.argv.slice(2);
 const indices=list.split(',').map(Number);
 if(!indices.length||indices.some(i=>!Number.isInteger(i)||i<746||i>785)||new Set(indices).size!==indices.length)throw Error('invalid orbit shard');
 if(!(Number(budget)>0))throw Error('invalid node budget');
 fs.mkdirSync(directory,{recursive:true});
 run(indices,directory,Number(budget));
}
