import {alternatingNativeClosure} from './native-conditional-ledger.mjs';

// The original physical projector omits index 2. Reindexing by a transposition
// keeps all existing equivalence classes and exposes that plane in a second pass.
export function swapNativeLedger(g,state,physical,y=0,z=2) {
 const {N,F}=g,V=N*F,first=N*y,last=N*z,shift=last-first;
 const swap=i=>(i>=first&&i<first+N)?i+shift:(i>=last&&i<last+N)?i-shift:i;
 const K=new Uint32Array(V),st=new Uint8Array(V),flags=new Uint8Array(V);
 for(let i=0;i<V;i++){const j=swap(i);K[j]=swap(state.K[i]);st[j]=state.st[i];flags[j]=physical[i];}
 return {state:{K,st},physical:flags};
}

export function promoteMarkedPlane(g,partial,existing,fullBare,fixed,sha,certifiedOffsets=[931]) {
 const physical=new Uint8Array(existing),offset=2*g.N,exteriors=certifiedOffsets;
 for(let k=0;k<g.N;k++){const original=fullBare[offset+k];if(physical[offset+k]&&original&&physical[offset+k]!==original)throw Error('contradictory input');if(original)physical[offset+k]=original;}
 for(const x of exteriors){if(physical[offset+x]===1)throw Error('exterior input disagrees with unconditional positives');physical[offset+x]=2;}
 const preserve=(base,addition)=>{let added=0;for(let i=0;i<base.length;i++)if(addition[i]){if(base[i]&&base[i]!==addition[i])return {kind:'incompatible projection charts',index:i,prior:base[i],next:addition[i]};if(!base[i]){base[i]=addition[i];added++;}}
  return added;};
 const steps=[];let state=partial;
 for(let round=1;round<=8;round++){
  const sw=swapNativeLedger(g,state,physical),explored=alternatingNativeClosure(g,sw.state,sw.physical,fixed,sha);steps.push({round,omitted_physical_fragment:0,checks:explored.checks});
  if(explored.conflict)return {steps,conflict:explored.conflict,chart:'transposes original fragment indices 0 and 2'};
  const orig=swapNativeLedger(g,explored.state,explored.physical),count=preserve(physical,orig.physical);if(typeof count!=='number')return {steps,conflict:count};
  const other=alternatingNativeClosure(g,orig.state,physical,fixed,sha);steps.push({round,omitted_physical_fragment:2,checks:other.checks});
  if(other.conflict)return {steps,conflict:other.conflict,chart:'original'};const count2=preserve(physical,other.physical);if(typeof count2!=='number')return {steps,conflict:count2};
  steps[steps.length-2].new_physical_statuses=count;steps[steps.length-1].new_physical_statuses=count2;state=other.state;
  if(!count&&!count2)return {steps,state,physical,stable:true};
 }
 return {steps,state,physical,stable:false};
}
