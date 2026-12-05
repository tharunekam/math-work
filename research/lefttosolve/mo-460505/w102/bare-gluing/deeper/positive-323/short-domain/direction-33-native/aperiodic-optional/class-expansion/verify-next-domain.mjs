import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {completePrimary} from './verify-native-signed-closure.mjs';
import {binaryRound} from './verify-all-lines.mjs';
import {verifyPrimary} from '../native-propagation/verify-all.mjs';
import {filterNativeUniverse} from '../../filter-all-original-supports.mjs';
import {rebuildNativeRows} from '../../../../template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');

export function survivingMandatoryDomain(g,hosts,flags,prior,bank,filt,cap,physicalCheck){const{N,F,rep,add,sub}=g,negative=prior.slice(),set=(d,t)=>{const i=N*d+t;negative[i>>3]|=1<<(i&7);};
 for(let f=0;f<F;f++){const inside=[],outside=[];for(let x=0;x<N;x++){const s=flags[N*f+x];if(s===1)inside.push(x);if(s===2)outside.push(x);}
  for(let i=1;i<inside.length;i++)for(let j=0;j<i;j++){const x=inside[i],y=inside[j],d=rep[sub(x,y)],s=add(x,y);for(const z of outside){const t=add(z,s),m=N*d+t;if(negative[m>>3]&(1<<(m&7)))continue;set(d,t);set(rep[add(d,t)],t);set(rep[sub(d,t)],t);}}
 }
 const shorts=[...new Set([1,...hosts.flat().filter(r=>r[1]===0).map(r=>r[0])])],fs=new Set(shorts),forbidden=new Set();for(let i=1;i<shorts.length;i++)for(let j=0;j<i;j++){forbidden.add(rep[add(shorts[i],shorts[j])]);forbidden.add(rep[sub(shorts[i],shorts[j])]);}
 if(shorts.some(d=>forbidden.has(d)))throw Error('Fixed short cap needs separate certificate');
 let rows=bank.filter(r=>!r.short.some(x=>forbidden.has(x))&&r.short.every((x,i)=>r.short.slice(0,i).every(y=>!fs.has(rep[add(x,y)])&&!fs.has(rep[sub(x,y)]))));
 const capFiltered=rows.length,grades=[];let choices=null;
 for(const host of hosts){const grade=filt(g,{flags,mask:negative,first:host,nativeRows:rows});grades.push(grade.counts);choices=grade.buckets;rows=choices.flat();}
 const counts=choices.map(B=>B.length),eq=(row,host)=>row.cells.every(([d,t])=>new Map(host).get(d)===t),settled=choices.map(B=>B.some(r=>hosts.some(h=>eq(r,h)))),order=counts.map((v,i)=>[v,i]).filter(([v,i])=>!settled[i]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]),support=order[0][1],arr=choices[support],rejected=[],retained=[],bounded=arr.length>30;
 for(const r of arr){if(bounded){retained.push(r.id);continue;}const args={...g,native:g.D,flags,primary:hosts[0],secondary:hosts[1],additionalHosts:[...hosts.slice(2),r.cells],extra:[]},test=cap(args);
  if(test.reason==='capacity'){const n=physicalCheck({...args,witness:test});rejected.push({id:r.id,physical_joins:n,certificate:test});}else retained.push(r.id);
 }
 return {negative,receipt:{input_native_rows:bank.length,after_fixed_cap:capFiltered,grades,counts,settled,mandatory_support:support,candidates:arr.map(r=>r.id),pencil_cutoff:30,pencil_skipped:bounded,rejected,retained}};
}

export function fixedNativeInputs(k){
 const j=k===1660?0:1,pre=read('../native-propagation/signed-domain.json'),bms=read('../../../../template-bank/joint-independent/global-cap/native-36-original-survivor-bitmaps.json').supports,
 cat=read('../../fixed-host-quotient.json').catalogue,old=read('../../after-reduced-signed-clauses-all-native.json'),op=read('../optional-census.json'),proj=read('./signed-projection.json'),
 root30=read('../../ambient-pencils/native-domains/1660-030-third/complete-root.json');
 const {E}=verifyPrimary(k,op,old,bms,cat),g=E.G,prior=E.negative,add=(d,t)=>{for(const a of[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){let n=g.N*a+t;prior[n>>3]|=1<<(n&7);}};
 for(const [d,t]of [...pre.fresh,...root30.new_families_under_D33,...read('./primary-'+k+'-signed.json').direct_families,...proj.new_signed_orbits,...(j?[]:[[112,1265]])])add(d,t);
 const removed=proj.models[j],gone=Array.from({length:36},()=>new Set());for(const [s,i]of [...removed.earlier_removed,...removed.removed,...(j?[]:[[19,1301]])])gone[s].add(i);
 const masks=pre.models[j].updated_domains,bank=[];rebuildNativeRows(cat,bms.map((r,i)=>({...r,survivor_bitmap:masks[i][2]})),gone,r=>bank.push(r));
 assert.equal(bank.length,j?22372:21195);return {bank,prior};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [directory,v,...ids]=process.argv.slice(2),k=Number(v);
 if(!directory||![1660,1664].includes(k)||!ids.length)throw Error('Usage: node verify-next-domain.mjs INPUT_DIRECTORY 1660|1664 CASE_IDS...');
 const {g,state,primary}=completePrimary(directory,k),{bank,prior}=fixedNativeInputs(k),cases=read('../../primary-'+k+'-native-35.json').cases;
 for(const id of ids){const i=Number(id),tag=String(i).padStart(3,'0'),dir='./fixed-binary-'+k+'/',
 rec=read(dir+'next-'+tag+'.json'),old=read(dir+'case-'+tag+'.json'),hosts=[primary,cases[i].cells];
 assert.deepEqual(rec.secondary_native,cases[i].unconditioned_row);assert.equal(rec.prior_native_rows,bank.length);assert.equal(rec.prior_signed,hash(prior));
 let cur=state;for(const w of old.result.waves){assert.equal(w.conflict,undefined);const h=binaryRound(g,cur.K,cur.flags,hosts,true);assert.equal(h.conflict,undefined);assert.equal(hash(h.flags),w.flags);assert.equal(hash(new Uint8Array(h.K.buffer)),w.classes);cur=h;}
 assert.equal(hash(cur.flags),rec.physical_flags);assert.equal(hash(new Uint8Array(cur.K.buffer)),rec.physical_classes);
 let used=bank;if(rec.previous_support_cut){const earlier=read('../../ambient-pencils/native-domains/'+k+'-'+tag+'.json');assert.deepEqual(rec.previous_support_cut,[earlier.examined_support,earlier.passed]);used=bank.filter(row=>row.support!==earlier.examined_support||earlier.passed.includes(row.id));}
 const out=survivingMandatoryDomain(g,hosts,cur.flags,prior,used,filterNativeUniverse,testTwoHosts,verifyTwoHostPencil);
 assert.deepEqual(out.receipt,rec.third);assert.equal(hash(out.negative),rec.signed_with_conditional_exteriors);assert.equal(rec.status,rec.third.retained.length?'held':'excluded');
 console.log(JSON.stringify({primary:k,case:i,support:rec.third.mandatory_support,retained:rec.third.retained,status:rec.status}));
 }
}
