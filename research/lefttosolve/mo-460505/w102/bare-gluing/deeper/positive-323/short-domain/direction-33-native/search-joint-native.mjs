import {enumerateMandatoryHost,verifyNativeGrades} from './marked-host-rules.mjs';
import {testTwoHosts} from '../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../double-projection/refined-native/verify-row.mjs';

export function searchNativeChoices(g, {native, flags, primary, secondary, negativeMask, templateBank,
    additional = [], maxIndividual = 28, maxJoint = 80, targets = [[17,742],[33,393],[35,112],[15,255],[45,281],[5,32],[16,377],[250,2098]]}) {
  const known = [...additional];
  const knownShort = known.filter(q=>q[1]===0).map(q=>q[0]);
  for(let d=1;d<g.N;d++)if(g.rep[d]===d&&native[d]===0)knownShort.push(d);
  const finished=[], examined=[], tried=new Set(), memo=new Map();
  let jointCalls=0;

  function compareHosts(hosts) {
    const short=new Set(knownShort), tables=hosts.map(h=>new Map(h));
    for(let j=0;j<tables.length;j++){
      const h=tables[j];
      for(const [d,v] of h)if(v===0)short.add(d);
      for(let i=0;i<j;i++){
        const previous=tables[i],common=[...h.keys()].filter(d=>previous.has(d));
        for(const x of common)if(previous.get(x)!==h.get(x))return {reason:'different_signed_values',i,j,x};
        if(common.length===13)continue;
        if(common.length>1)return {reason:'shared_two_directions',i,j,common:common.slice(0,2)};
        if(common.length&&h.get(common[0])!==0)return {reason:'common_nonshort',i,j,x:common[0]};
      }
    }
    for(const a of short)for(const b of short)if(b<a){
      for(const c of [g.rep[g.sub(a,b)],g.rep[g.add(a,b)]])if(short.has(c))return {reason:'three_collinear_shorts',short:[a,b,c]};
    }
    return null;
  }
  function assess(tables, joint) {
    const key=JSON.stringify(tables.map(h=>JSON.stringify(h)));
    if(memo.has(key))return memo.get(key);
    if(joint&&jointCalls>=maxJoint)return {witness:null,joins:0};
    const args={...g,native,flags,primary,secondary,additionalHosts:tables,extra:known};
    let witness=compareHosts([primary,secondary,...tables]), joins=0;
    if(!witness){
      if(joint)jointCalls++;
      const result=testTwoHosts(args);
      if(result.reason==='capacity'){
        joins=verifyTwoHostPencil({...args,witness:result});
        witness=result;
      }
    }
    const out={witness,joins};
    memo.set(key,out);
    return out;
  }

  function tryPairs() {
    const viable=entry=>entry.cases.filter(h=>!h.witness);
    const ordered=finished.slice().sort((a,b)=>viable(a).length-viable(b).length);
    const groups=[];
    for(let i=0;i<ordered.length;i++)for(let j=i+1;j<ordered.length;j++)groups.push([ordered[i],ordered[j]]);
    if(ordered.length>=3)groups.push(ordered.slice(0,3));
    const size=batch=>batch.reduce((n,r)=>n*viable(r).length,1);
    groups.sort((a,b)=>size(a)-size(b));
    for(const batch of groups){
      const key=batch.map(a=>a.axis).sort((a,b)=>a-b).join('.');
      if(tried.has(key)||size(batch)>maxJoint)continue;
      tried.add(key);
      const alternatives=batch.map(viable);
      const tuples=alternatives.reduce((rows,domain)=>rows.flatMap(xs=>domain.map((_,i)=>[...xs,i])),[[]]);
      const trials=[];
      for(const choice of tuples){
        const tables=choice.map((index,j)=>alternatives[j][index].cells);
        const {witness,joins}=assess(tables,true);
        if(!witness)break;
        trials.push({choice,witness,joins});
      }
      if(trials.length===tuples.length)return {constraints:batch,joint_trials:trials};
    }
    return null;
  }

  for(const [axis,total] of targets){
    if(native[axis]!==total||total===0)throw Error('invalid mandatory signed root');
    const inputs={primary,secondary,native,flags,negativeMask,templateBank,additional,axis,total};
    const proof=enumerateMandatoryHost(g,inputs);
    if(proof.good.length>maxIndividual){
      examined.push([axis,total,proof.good.length,null]);
      continue;
    }
    const literal=verifyNativeGrades({...g,baseSigned:native,first:primary,second:secondary,flags,
      negativeMask,templateBank,additional,axis,total,proof});
    const other=enumerateMandatoryHost(g,{...inputs,descending:false});
    const keys=rows=>rows.map(h=>JSON.stringify(h.cells)).sort();
    if(JSON.stringify(keys(proof.good))!==JSON.stringify(keys(other.good)))throw Error('quotient enumerations disagree');
    const cases=other.good.map(h=>({cells:h.cells,...assess([h.cells],false)}));
    for(const record of cases)if(record.witness&&record.witness.reason!=='capacity')throw Error('individual local check omitted an incompatibility');
    const summary={axis,total,proof,cases,literal},live=cases.filter(h=>!h.witness).length;
    finished.push(summary);
    examined.push([axis,total,cases.length,live]);
    if(live===0)return {status:'excluded',constraints:[summary],joint_trials:[],examined};
    const close=tryPairs();
    if(close)return {status:'excluded',...close,examined};
  }
  return {status:'bounded',examined};
}
