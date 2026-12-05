import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {ambientStart} from '../verify-ambient.mjs';
import {reverseProject} from '../reverse-all-fragments.mjs';
import {inputs as signedInputs} from '../../aperiodic-optional/search-optional.mjs';
import {filterNativeUniverse as filt} from '../../filter-all-original-supports.mjs';
import {rebuildNativeRows} from '../../../../template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const sha=b=>createHash('sha256').update(b).digest('hex');

export function childInputs(directory,k) {
 const {E,g,state}=ambientStart(directory,k), {N,F}=g;
 const prior=read('../../after-reduced-signed-clauses-all-native.json');
 const m=prior.models.find(x=>x.primary===k);
 const O=read('../../../../template-bank/joint-independent/global-cap/native-36-original-survivor-bitmaps.json').supports;
 const bank=[];
 rebuildNativeRows(read('../../fixed-host-quotient.json').catalogue,O.map((x,i)=>({...x,survivor_bitmap:m.updated_original_domains[i][2]})),Array.from({length:36},()=>new Set()),r=>bank.push(r));
 assert.equal(bank.length,m.retained);
 const masks=[1660,1664].map(id=>signedInputs(id).negative);
 const base=Uint8Array.from(masks[0],(b,i)=>b&masks[1][i]);
 assert.equal(sha(base),prior.total_sha256);
 const hostShort=E.primary.filter(([,v])=>v===0).map(([a])=>a);
 function scorer(){ return function score(state,second){
   const signed=base.slice(),X=Array.from({length:F},()=>[]);
   for(let f=0;f<F;f++){const pts=X[f],out=[];for(let i=0;i<N;i++){const v=state.flags[N*f+i];if(v===1)pts.push(i);else if(v===2)out.push(i);}
     for(let i=1;i<pts.length;i++)for(let j=0;j<i;j++){const d=g.rep[g.sub(pts[i],pts[j])],s=g.add(pts[i],pts[j]);for(const z of out){const t=g.add(s,z),v=N*d+t;if(signed[v>>3]>>(v&7)&1)continue;for(const a of [d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){const l=N*a+t;signed[l>>3]|=1<<(l&7);}}}}
   const fixed=[...new Set([1,...hostShort,...second.filter(([,t])=>t===0).map(([d])=>d)])],fs=new Set(fixed),ban=new Set();
   for(const a of fixed)for(const b of fixed)if(a<b){ban.add(g.rep[g.add(a,b)]);ban.add(g.rep[g.sub(a,b)]);}
   const cand=bank.filter(r=>{if(r.short.some(a=>ban.has(a)))return false;for(let i=1;i<r.short.length;i++)for(let j=0;j<i;j++)if(fs.has(g.rep[g.add(r.short[i],r.short[j])])||fs.has(g.rep[g.sub(r.short[i],r.short[j])]))return false;return true;});
   const grades=filt(g,{flags:state.flags,mask:signed,first:second,nativeRows:cand});
   return {levels:grades.buckets.map(r=>r.length),buckets:grades.buckets,signed,counts:grades.counts,input_after_mixed_short_cap:cand.length};
 };

 }
 return {E,g,state,score:scorer(),bank};
}
export function childState(env,record){
 const {E,g}=env,second=E.cases[record.i];
 if(second.outcome!=='retained')throw Error('Original second host excluded.');
 let state=env.state;const hosts=[E.primary,second.cells];
 for(const want of record.old_waves){
  state=reverseProject(g,{...state,hosts,extra:[]});
  if(state.failure)throw Error('Unexpected earlier contradiction.');
  assert.deepEqual([sha(new Uint8Array(state.K.buffer)),sha(state.flags)],[want.classes,want.flags]);
 }
 return {state,second:second.cells};
}
export function checkChild(env,record){
 const {E,g,bank}=env,{state,second}=childState(env,record);
 const scored=env.score(state,second);
 assert.equal(bank.length,record.updated_input_rows);
 assert.equal(scored.input_after_mixed_short_cap,record.intermediate_cap);
 assert.equal(sha(scored.signed),record.pair_exterior_mask);
 assert.deepEqual(scored.counts,record.preliminary_grade_counts);
 assert.deepEqual(scored.levels,record.remaining_by_support);
 const B=scored.buckets[record.examined_support],ids=B.map(v=>v.id);
 assert.deepEqual(ids,record.before_positive);
 assert.deepEqual([...record.passed,...record.checked.map(x=>x.id)].sort((a,b)=>a-b),ids.slice().sort((a,b)=>a-b));
 const index=new Map(B.map(x=>[x.id,x]));let joins=0;
 for(const leaf of record.checked){
  const count=verifyTwoHostPencil({...g,native:g.D,flags:state.flags,primary:E.primary,secondary:second,additionalHosts:[index.get(leaf.id).cells],extra:[],witness:leaf.proof});
  assert.equal(count,leaf.joins);joins+=count;
 }
 return {native35:record.i,support:record.examined_support,initial:ids.length,ruled_out:record.checked.length,remaining:record.passed,physical_joins:joins};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [dir,k,...paths]=process.argv.slice(2);
 if(!dir||![1660,1664].includes(Number(k))||!paths.length)throw Error('Use INPUTS PRIMARY CASE.json ...');
 const env=childInputs(dir,Number(k));for(const p of paths){const r=JSON.parse(readFileSync(p));assert.equal(r.k,Number(k));console.log(JSON.stringify(checkChild(env,r)));}
}
