import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {physicalInput} from './replay-physical.mjs';
import {verifyPrimary} from '../native-propagation/verify-all.mjs';
import {rebuildNativeRows} from '../../../../template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');
const put=(g,b,d,t)=>{for(const a of [d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){const i=g.N*a+t;b[i>>3]|=1<<(i&7);}};
const count=b=>b.reduce((sum,x)=>{while(x){sum++;x&=x-1;}return sum;},0);

export function newSignedFamilies(E, prior, indices) {
 const {N,add,sub,rep}=E.G,bits=prior.slice(),seen=new Map(),proofs=[];
 for(const j of indices){
  const f=Math.floor(j/N),z=j%N,P=E.positives[f];if(E.bare[j])throw Error('Previously classified exterior in expansion');
  for(let a=1;a<P.length;a++)for(let b=0;b<a;b++){
   const x=P[b],y=P[a],d=rep[sub(x,y)],t=add(z,add(x,y)),n=N*d+t;if((bits[n>>3]>>(n&7))&1)continue;
   const axes=[d,rep[add(d,t)],rep[sub(d,t)]],h=Math.min(...axes);for(const a of axes){const v=N*a+t;bits[v>>3]|=1<<(v&7);}
   const key=N*h+t;if(seen.has(key))throw Error('Duplicate family');seen.set(key,true);proofs.push([h,t,f,x,y,z]);
  }
 }
 return {bits,proofs};
}

export function intersectClasses(G,originalRows,mask,excluded,old,bms,catalogue,nativeAxes,rebuild){
 const {N,rep,add,sub}=G,has=(b,d,t)=>!!(b[((N*d+t)>>3)]&(1<<((N*d+t)&7))),set=(b,d,t)=>{const i=N*d+t;b[i>>3]|=1<<(i&7);},native=new Set(nativeAxes),results=[],or=[],newFamilies=[],combined=old.slice();
 for(let p=0;p<2;p++){
  const potential=new Uint8Array(old.length),survivors=Array(36).fill(0),removed=[],original=originalRows[p].updated_domains,trim=excluded[p],priorMasks=original.map((v,i)=>({...bms[i],survivor_bitmap:v[2]}));
  rebuild(catalogue,priorMasks,Array.from({length:36},()=>new Set()),v=>{
   if(trim.some(([s,id])=>v.support===s&&v.id===id))return;
   const bad=v.cells.find(([d,t])=>has(mask[p],d,t));if(bad){removed.push([v.support,v.id,...bad]);return;}
   survivors[v.support]++;for(const [d,t] of v.cells)set(potential,d,t);
  });
  if(originalRows[p].retained!==survivors.reduce((a,b)=>a+b,0)+trim.length+removed.length)throw Error('Native table count mismatch');
  if(survivors.some(n=>!n))throw Error('Empty necessary support: extract root proof');
  results.push({primary:originalRows[p].primary,earlier_removed:trim,removed,remaining_by_support:survivors});or.push(potential)
 }
 for(let d=1;d<N;d++)if(d===rep[d])for(let t=0;t<N;t++)if(!has(old,d,t)){
  const x=rep[add(d,t)],y=rep[sub(d,t)],h=rep[t];if(t>0&&(d===h||d!==Math.min(d,x,y)))continue;
  const anchored=t>0&&[d,x,y,h].some(v=>native.has(v)),reason=mask.map((b,i)=>has(b,d,t)?'signed':anchored&&!has(or[i],d,t)?'unsupported_native':null);
  if(reason.every(Boolean)){newFamilies.push([d,t,...reason]);for(const a of[d,x,y])set(combined,a,t);}
 }
 return {results,newFamilies,combined};
}

function checkPrimary(directory,k,optional,old,bms,catalogue,account,finished) {
 const {g,state,expansion}=physicalInput(directory,k);
 const physical=read('primary-'+k+'-physical.json');
 assert.deepEqual(expansion.summary,physical.result);
 assert.equal(hash(state.flags),physical.old_flags_sha256);
 assert.equal(hash(new Uint8Array(state.K.buffer)),physical.old_class_sha256);
 const {E}=verifyPrimary(k,optional,old,bms,catalogue);
 E.bare=state.flags;
 for(const [d,t] of [...account.fresh,...finished.new_families_under_D33])put(g,E.negative,d,t);
 const evidence=read('primary-'+k+'-signed.json');
 assert.equal(hash(E.negative),evidence.prior_signed_sha256);
 const {bits,proofs}=newSignedFamilies(E,E.negative,expansion.more);
 assert.deepEqual(proofs,evidence.direct_families);
 assert.equal(hash(bits),evidence.sha256);
 return {G:g,prior:E.negative,mask:bits,flags:state.flags,added:new Set(expansion.more)};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
 const [directory]=process.argv.slice(2);
 if(!directory)throw Error('Usage: node verify-signed.mjs INPUT_DIRECTORY');
 const optional=read('../optional-census.json'),old=read('../../after-reduced-signed-clauses-all-native.json'),
 bms=read('../../../../template-bank/joint-independent/global-cap/native-36-original-survivor-bitmaps.json').supports,
 catalogue=read('../../fixed-host-quotient.json').catalogue,account=read('../native-propagation/signed-domain.json'),
 finished=read('../../ambient-pencils/native-domains/1660-030-third/complete-root.json');
 const p=[1660,1664].map(k=>checkPrimary(directory,k,optional,old,bms,catalogue,account,finished)),G=p[0].G;
 const evidence=read('common-physical.json'),physical=[];
 for(const i of [...new Set([...p[0].added,...p[1].added])].sort((a,b)=>a-b)) {
  const signs=p.map(x=>x.flags[i]);
  if(!signs.includes(1)&&signs.some(v=>v!==2)&&signs.every((v,k)=>v===2||p[k].added.has(i)))
   physical.push([i,...signs.map(v=>v===2?'prior':'new')]);
 }
 assert.deepEqual(physical,evidence.new_common_exteriors);
 assert.equal(new Set(physical.map(r=>Math.floor(r[0]/G.N))).size,evidence.fragments);
 const previous=Uint8Array.from(p[0].prior,(v,i)=>v&p[1].prior[i]);
 assert.equal(hash(previous),finished.joint_signed_sha256);
 const out=intersectClasses(G,account.models,p.map(x=>x.mask),[[[19,2519]],[]],previous,bms,catalogue,account.native_projective_axes,rebuildNativeRows);
 const result=read('signed-projection.json');
 assert.equal(hash(previous),result.previous_sha256);
 assert.equal(count(previous),result.previous);
 assert.deepEqual(out.results,result.models);
 assert.deepEqual(out.newFamilies,result.new_signed_orbits);
 assert.equal(count(out.combined),result.total);
 assert.equal(hash(out.combined),result.sha256);
 console.log(JSON.stringify({scope:'323 D(1297)=33',physical:physical.length,new_signed_families:out.newFamilies.length,total:result.total,sha256:result.sha256}));
}
