'use strict';

const fs=require('node:fs');
const path=require('node:path');
const {execFileSync}=require('node:child_process');
const {advanceRankTwenty}=require('./depth20_seven_checkpoint.js');
const ledger=require('./moving_signed_deadline_search.js');
const [binaryArg, checkpoint, secondsArg='150']=process.argv.slice(2);
const seconds=Number(secondsArg);
if(!binaryArg||!checkpoint||!(seconds>0)||!Number.isFinite(seconds)) {
  throw Error('expected native binary, durable JSON checkpoint, positive seconds');
}
const binary=path.resolve(binaryArg);
const engine={signedState:ledger.signedState,candidates:ledger.candidates,
  solve(seed,cutoff,target) {
    return JSON.parse(execFileSync(binary,['--pair-leaves',target,...cutoff,...seed].map(String),{encoding:'utf8'}));
  }};
const state=JSON.parse(fs.readFileSync(checkpoint,'utf8'));
const start=Date.now();
let completed=0;
while(!state.complete && (completed===0 || Date.now()-start<1000*seconds)){
  const previous=state.current_eighth;
  const progress=advanceRankTwenty(state,engine,0);
  if(!progress && previous===state.current_eighth && !state.complete) throw Error('checkpoint made no progress');
  const next=checkpoint+'.tmp-'+process.pid;
  fs.writeFileSync(next,JSON.stringify(state,null,2)+'\n',{flag:'wx'});
  fs.renameSync(next,checkpoint);
  completed+=progress;
  process.stdout.write(JSON.stringify({eighth:state.current_eighth,ninths:state.completed_ninths_at_current_eighth.length,
    visits:state.visits,cutoff:state.strict_current_cutoff,complete:state.complete})+'\n');
}

