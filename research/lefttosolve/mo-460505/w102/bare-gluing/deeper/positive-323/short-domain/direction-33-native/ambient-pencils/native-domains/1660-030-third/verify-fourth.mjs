import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {childInputs,childState} from '../verify-native-domains.mjs';
import {thirdState,optionalCommon} from './verify-six.mjs';
import {filterNativeUniverse as filt} from '../../../filter-all-original-supports.mjs';
import {verifyTwoHostPencil} from '../../../../double-projection/refined-native/verify-row.mjs';

const json=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');
export function fourthCandidates(env,outer,thirdRow,mask) {
 const {g,E}=env,first=E.primary,second=outer.second,{state:st,third}=thirdState(env,thirdRow,outer),hosts=[first,second,third];
  const old=env.score(st,second);for(let j=0;j<mask.length;j++)old.signed[j]|=mask[j];
  const fixed=[...new Set([1,...hosts.flat().filter(([,t])=>!t).map(([a])=>a)])],fs=new Set(fixed),ban=new Set();
  for(const a of fixed)for(const b of fixed)if(a<b){ban.add(g.rep[g.add(a,b)]);ban.add(g.rep[g.sub(a,b)]);}
  if(fixed.some(a=>ban.has(a)))throw Error('three fixed shorts collinear, extract proof before further work');
  const oldRows=old.buckets.flat(),nonConflict=r=>{if(r.short.some(a=>ban.has(a)))return false;for(let u=1;u<r.short.length;u++)for(let v=0;v<u;v++)if(fs.has(g.rep[g.add(r.short[u],r.short[v])])||fs.has(g.rep[g.sub(r.short[u],r.short[v])]))return false;return true;};
  const available=oldRows.filter(nonConflict),tested=filt(g,{nativeRows:available,first:third,flags:st.flags,mask:old.signed}),lev=tested.buckets.map(x=>x.length);
  const eq=(a,b)=>a.length===b.length&&a.every(([d,t])=>new Map(b).get(d)===t),settled=tested.buckets.map(B=>B.some(r=>hosts.some(h=>eq(r.cells,h))));
  const ix=lev.map((n,j)=>[n,j]).filter(([,j])=>!settled[j]).sort((a,b)=>a[0]-b[0]||a[1]-b[1])[0][1],B=tested.buckets[ix];

 return {g,E,st,hosts,first,second,third,oldRows,available,lev,settled,ix,B,counts:tested.counts,signed:old.signed};
}
export function replayFourth(f,q) {
 const {g,st,first,second,third,oldRows,available,lev,settled,ix,B}=f;
 assert.deepEqual([oldRows.length,available.length,lev,settled,ix,B.map(r=>r.id),f.counts,hash(f.signed)],
 [q.possible_before_third,q.after_all_fixed_cap,q.after_geometric_and_signed,q.settled,q.chosen_support,q.filtered,q.grades,q.cell_hash]);
 const ids=q.evidence.map(c=>c.native_id).concat(q.retained).sort((a,b)=>a-b);
 assert.deepEqual(ids,B.map(r=>r.id).sort((a,b)=>a-b));
 const b=new Map(B.map(r=>[r.id,r.cells]));let joins=0;
 for(const c of q.evidence){const n=verifyTwoHostPencil({...g,native:g.D,flags:st.flags,primary:first,secondary:second,additionalHosts:[third,b.get(c.native_id)],extra:[],witness:c.proof});assert.equal(n,c.physical);joins+=n;}
 return {third:q.third_id,compulsory_support:ix,original_signed_ids:ids,physical_exclusions:q.evidence.length,replayed_joins:joins,surviving:q.retained};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const env=childInputs(process.argv[2],1660),mask=optionalCommon(),original=json('../1660-030.json'),outer=childState(env,original),thirds=json('./six-signed-planes.json');
 for(const id of thirds.retained){
  const r=thirds.rows.find(r=>r.third_id===id),q=json('./fourth-'+id+'.json');
  assert.equal(r.primary,q.primary);assert.equal(r.third_id,q.third_id);assert.equal(r.native35_index,q.secondary_index);
  console.log(JSON.stringify(replayFourth(fourthCandidates(env,outer,r,mask),q)));
 }
}
