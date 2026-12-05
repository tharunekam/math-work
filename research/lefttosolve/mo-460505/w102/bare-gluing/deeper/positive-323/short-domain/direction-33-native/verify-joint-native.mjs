import {verifyNativeGrades} from './marked-host-rules.mjs';
import {verifyTwoHostPencil} from '../double-projection/refined-native/verify-row.mjs';
export function verifyAdditionalNativeHosts({cert, flags, first, secondary, native, templateBank, negativeMask, geometry}) {
  const eq=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error('certificate mismatch');};
  const {N,F,add,sub,opp,rep}=geometry;
  eq(cert.sample,323);if(cert.conditional_on[0]!==1297||cert.conditional_on[1]!==33)throw Error("expected marked D(1297)=33");
  if(!first.some(([d,t])=>d===cert.conditional_on[0]&&t===cert.conditional_on[1]))throw Error('incorrect first host');
  const fixed=[...cert.extra], local=Array.from({length:26},(_,i)=>i+1).filter(x=>rep[x]===x);
  for(let j=0;j<templateBank.length;j++){const t=templateBank[j];if(t&&!templateBank[13*Math.floor(j/13)+local.indexOf(rep[t])])throw Error('short fourth axis');}
  if(!cert.constraints.length)throw Error('no exhaustive native partitions');
  let choices=0, joins=0;const pending=[];
  for(const c of cert.constraints){
    const {axis,total,proof,cases}=c;if(!total||native[axis]!==total)throw Error('missing native orbit');
    const receipt=verifyNativeGrades({...geometry,baseSigned:native,first,second:secondary,flags,negativeMask,templateBank,additional:cert.extra,axis,total,proof});eq(receipt,c.literal);choices+=receipt.tested;
    const keys=a=>a.map(q=>JSON.stringify(q.cells)).sort();eq(keys(cases),keys(proof.good));const open=[];
    for(const h of cases){if(!h.witness){eq(h.joins,0);open.push(h.cells);continue;}eq(h.witness.reason,'capacity');
      const n=verifyTwoHostPencil({...geometry,native,flags,primary:first,secondary:secondary,additionalHosts:[h.cells],extra:fixed,witness:h.witness});eq(n,h.joins);joins+=n;}
    pending.push(open);
  }
  const expected=pending.reduce((a,list)=>a.flatMap(prefix=>list.map((h,i)=>[...prefix,i])),[[]]);
  eq(cert.joint_trials.map(t=>t.choice),expected);
  for(const trial of cert.joint_trials){const hosts=trial.choice.map((i,j)=>pending[j][i]),w=trial.witness;
    if(w.reason==='capacity'){const n=verifyTwoHostPencil({...geometry,native,flags,primary:first,secondary:secondary,additionalHosts:hosts,extra:fixed,witness:w});eq(n,trial.joins);joins+=n;}
    else if(w.reason==='three_collinear_shorts'){const [a,b,c]=w.short,S=new Set(fixed.filter(r=>r[1]===0).map(r=>r[0]));for(let i=1;i<N;i++)if(rep[i]===i&&native[i]===0)S.add(i);for(const h of [first,secondary,...hosts])for(const [d,v]of h)if(v===0)S.add(d);
      if(new Set(w.short).size!==3||![a,b,c].every(x=>S.has(x))||![rep[add(a,b)],rep[sub(a,b)]].includes(c))throw Error('unproved cap conflict');}
    else if(['different_signed_values','shared_two_directions','common_nonshort'].includes(w.reason)){
      const H=[first,secondary,...hosts].map(h=>new Map(h)),a=H[w.i],b=H[w.j];if(!a||!b||w.i===w.j)throw Error('bad host pair');
      if(w.reason==='different_signed_values'){if(!a.has(w.x)||!b.has(w.x)||a.get(w.x)===b.get(w.x))throw Error('matching signed cell');}
      else{const common=[...a.keys()].filter(x=>b.has(x));if(common.length===13)throw Error('hosts can coincide');if(w.reason==='shared_two_directions'&&common.length<2)throw Error('small intersection');if(w.reason==='common_nonshort'&&(!common.includes(w.x)||a.get(w.x)===0&&b.get(w.x)===0))throw Error('unproved nonshort intersection');}}
    else throw Error('unknown joint witness');
  }
  return {table_choices:choices,geometric_join_steps:joins,joint_combinations:expected.length,remaining:0};
}

