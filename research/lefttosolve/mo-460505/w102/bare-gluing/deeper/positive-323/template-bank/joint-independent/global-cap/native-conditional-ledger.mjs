import {buildPencilLedger} from './native-vector-pencil-equivalences.mjs';
import {propagateClassCosets} from './conditional-native-class-cosets.mjs';

export function reconcileLabels(g,state,extra) {
  const st=new Uint8Array(state.st);
  for(let k=0;k<extra.length;k++)if(extra[k]&&(k/g.N|0)!==2) {
    const c=state.K[k],v=extra[k];
    if(st[c]&&st[c]!==v)return {conflict:{kind:'already certified opposite point memberships',physical:k,class_id:c,prior:st[c],new_value:v}};
    st[c]=v;
  }
  return {K:state.K,st};
}

export function anchoredPencils(g,start,fixed,target,sha) {
  const checks=[];let state=start;
  for(let round=0;round<4;round++) {
    state=buildPencilLedger(g,state,fixed);
    if(state.conflict)throw Error('historical pencil contradiction '+JSON.stringify(state.conflict));
    const digest=sha(state.physical);checks.push({...state.stats,physical_sha256:digest});
    if(digest===target)return {state,checks};
  }
  throw Error('historical membership ledger differs: '+JSON.stringify(checks));
}

export function alternatingNativeClosure(g,start,extra,fixed,sha,maxRounds=4) {
  const checks=[];let state=start,previous=null,physical=null;
  for(let round=1;round<=maxRounds;round++) {
    const joined=reconcileLabels(g,state,extra);if(joined.conflict)return {checks,conflict:joined.conflict};
    const inside=propagateClassCosets({...g,K:joined.K,st:joined.st},extra,fixed);
    if(inside.conflict){checks.push({stage:'coset',steps:inside.completed_history});return {checks,conflict:inside.conflict};}
    if(!inside.stable)throw Error('unsettled inner Horn closure');
    physical=inside.physical;const hash=sha(physical);
    checks.push({stage:'coset',physical_sha256:hash,steps:inside.history});
    const augmented=reconcileLabels(g,state,physical);
    if(augmented.conflict)return {checks,conflict:augmented.conflict};
    if(previous===hash||round===maxRounds) return {checks,state:augmented,physical,stable:previous===hash};
    previous=hash;
    const next=buildPencilLedger(g,augmented,fixed);
    if(next.conflict){checks.push({stage:'pencil',steps:next.stats});return {checks,conflict:next.conflict};}
    checks.push({stage:'pencil',physical_sha256:sha(next.physical),steps:next.stats});state=next;extra=physical;
  }
  throw Error('invalid alternating-round bound');
}
