import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {childInputs,childState} from '../verify-native-domains.mjs';
import {thirdState} from '../1660-030-third/verify-six.mjs';
import {binaryRound,inspectBinary} from '../../../aperiodic-optional/class-expansion/verify-all-lines.mjs';
import {verifyPrimary} from '../../../aperiodic-optional/native-propagation/verify-all.mjs';
import {filterNativeUniverse} from '../../../filter-all-original-supports.mjs';
import {testTwoHosts} from '../../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../../double-projection/refined-native/verify-row.mjs';
import {rebuildNativeRows} from '../../../../../template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs';
const hash=b=>createHash('sha256').update(b).digest('hex');
const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)));
const A='../../../aperiodic-optional/',B=A+'class-expansion/';
function decodePhysical(summary){const raw=Buffer.from(summary.ordered_new_exteriors_base64,'base64'),a=[];let n=0,s=1,prev=-1;
 for(const t of raw){n+=(t&127)*s;if(t&128){s*=128;continue;}prev+=n+1;a.push(prev);n=0;s=1;}if(s!==1||a.length!==summary.physical_exteriors)throw Error('Incorrect physical membership ledger');return a;}

export function gatherFourth(g,hosts,flags,prior,bank,filt,cap,physicalCheck){const{N,F,rep,add,sub}=g,negative=prior.slice(),set=(d,t)=>{const i=N*d+t;negative[i>>3]|=1<<(i&7);};
 for(let f=0;f<F;f++){const inside=[],outside=[];for(let x=0;x<N;x++){const s=flags[N*f+x];if(s===1)inside.push(x);if(s===2)outside.push(x);}
  for(let i=1;i<inside.length;i++)for(let j=0;j<i;j++){const x=inside[i],y=inside[j],d=rep[sub(x,y)],s=add(x,y);for(const z of outside){const t=add(z,s),m=N*d+t;if(negative[m>>3]&(1<<(m&7)))continue;set(d,t);set(rep[add(d,t)],t);set(rep[sub(d,t)],t);}}
 }
 const shorts=[...new Set([1,...hosts.flat().filter(r=>r[1]===0).map(r=>r[0])])],fs=new Set(shorts),forbidden=new Set();for(let i=1;i<shorts.length;i++)for(let j=0;j<i;j++){forbidden.add(rep[add(shorts[i],shorts[j])]);forbidden.add(rep[sub(shorts[i],shorts[j])]);}
 if(shorts.some(d=>forbidden.has(d)))throw Error('Fixed short cap needs separate certificate');
 let rows=bank.filter(r=>!r.short.some(x=>forbidden.has(x))&&r.short.every((x,i)=>r.short.slice(0,i).every(y=>!fs.has(rep[add(x,y)])&&!fs.has(rep[sub(x,y)]))));
 const capFiltered=rows.length,grades=[];let choices=null;
 for(const host of hosts){const grade=filt(g,{flags,mask:negative,first:host,nativeRows:rows});grades.push(grade.counts);choices=grade.buckets;rows=choices.flat();}
 const counts=choices.map(B=>B.length),eq=(row,host)=>row.cells.every(([d,t])=>new Map(host).get(d)===t),settled=choices.map(B=>B.some(r=>hosts.some(h=>eq(r,h)))),order=counts.map((v,i)=>[v,i]).filter(([v,i])=>!settled[i]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]),support=order[0][1],arr=choices[support],rejected=[],retained=[],bounded=arr.length>30;
 for(const r of arr){if(bounded){retained.push(r.id);continue;}const args={...g,native:g.D,flags,primary:hosts[0],secondary:hosts[1],additionalHosts:[hosts[2],r.cells],extra:[]},test=cap(args);
  if(test.reason==='capacity'){const n=physicalCheck({...args,witness:test});rejected.push({id:r.id,physical_joins:n,certificate:test});}else retained.push(r.id);
 }
 return {negative,receipt:{input_native_rows:bank.length,after_fixed_cap:capFiltered,grades,counts,settled,mandatory_support:support,candidates:arr.map(r=>r.id),pencil_cutoff:30,pencil_skipped:bounded,rejected,retained}};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [directory,...ids]=process.argv.slice(2);if(!directory||!ids.length)throw Error('Usage: node verify-signed-fourth.mjs INPUT_DIRECTORY THIRD_IDS...');
 const k=1660,env=childInputs(directory,k),{g}=env,main=read('../1660-034.json'),outer=childState(env,main),
 old=read('../../../after-reduced-signed-clauses-all-native.json'),cat=read('../../../fixed-host-quotient.json').catalogue,
 bms=read('../../../../../template-bank/joint-independent/global-cap/native-36-original-survivor-bitmaps.json').supports,
 optional=read(A+'optional-census.json'),previous=read(A+'native-propagation/signed-domain.json'),cl=read(B+'signed-projection.json'),
 account=read('../1660-030-third/complete-root.json'),inside=read(B+'primary-1660-physical.json').result,extra=decodePhysical(inside),removed=cl.models[0];
 const {E}=verifyPrimary(k,optional,old,bms,cat),prior=E.negative,insert=(d,t)=>{for(const a of[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){const i=g.N*a+t;prior[i>>3]|=1<<(i&7);}};
 for(const [d,t]of [...previous.fresh,...account.new_families_under_D33,...read(B+'primary-1660-signed.json').direct_families,...cl.new_signed_orbits,[112,1265]])insert(d,t);
 const gone=Array.from({length:36},()=>new Set());for(const [s,i] of [...removed.earlier_removed,...removed.removed,[19,1301]])gone[s].add(i);
 const masks=previous.models[0].updated_domains,bank=[];rebuildNativeRows(cat,bms.map((r,i)=>({...r,survivor_bitmap:masks[i][2]})),gone,r=>bank.push(r));assert.equal(bank.length,21195);
 for(const name of ids){const id=Number(name),r=read('./row-'+id+'.json'),rec=read('./signed-fourth-'+id+'.json');
  assert.equal(r.status,'bounded');assert.equal(rec.third_id,id);
  const {state,third}=thirdState(env,r,outer),hosts=[env.E.primary,outer.second,third],flags=state.flags.slice();
  assert.equal(hash(flags),rec.initial_flags);assert.equal(hash(new Uint8Array(state.K.buffer)),rec.initial_classes);assert.equal(hash(prior),rec.prior_signed);
  if(rec.status==='excluded_by_exterior'){assert.ok(extra.includes(rec.conflict_index));assert.equal(flags[rec.conflict_index],1);continue;}
  for(const j of extra){assert.notEqual(flags[j],1);flags[j]=2;}
  let S={K:state.K,flags};
  for(const w of rec.waves){if(w.conflict){assert.equal(inspectBinary(g,S.K,S.flags,hosts,w.conflict),w.physical_steps);break;}
   const nx=binaryRound(g,S.K,S.flags,hosts,true);assert.equal(nx.conflict,undefined);
   assert.deepEqual([hash(nx.flags),hash(new Uint8Array(nx.K.buffer)),nx.edges,nx.merges,nx.positive,nx.negative],[w.flags,w.classes,w.edges,w.merges,w.positive,w.negative]);S=nx;}
  if(rec.status==='excluded_by_signed_path'){assert.ok(rec.waves.at(-1).conflict);continue;}
  const out=gatherFourth(g,hosts,S.flags,prior,bank,filterNativeUniverse,testTwoHosts,verifyTwoHostPencil);assert.deepEqual(out.receipt,rec.fourth);assert.equal(hash(out.negative),rec.fourth_signed_sha256);
  assert.equal(rec.status,out.receipt.retained.length?'bounded_fourth':'excluded_by_fourth');
  console.log(JSON.stringify({third:id,status:rec.status,fourth_support:rec.fourth.mandatory_support,retained:rec.fourth.retained}));
 }
}
