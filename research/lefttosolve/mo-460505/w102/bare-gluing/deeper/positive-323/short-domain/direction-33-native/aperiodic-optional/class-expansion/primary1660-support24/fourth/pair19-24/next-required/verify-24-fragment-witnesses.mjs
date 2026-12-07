/* Check only immutable, already-recorded positive contradictions. Line closure
 * and its per-fragment equivalence calculation never read a different fragment.
 * We therefore compute the exact signs on the fragments named by each witness.
 * The separate complete native catalogue checker verifies every mandatory domain.
 * This replay requires no geometric witness search. */
import assert from 'node:assert/strict';
import { readFileSync, existsSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import { prepareRoot, ops, verifyMarkedLeaf, sha } from '../../../verify.mjs';

const worlds=[134,80,93,97,141,72,118,191,91,126,127,165,183,190,73,76,96,105,119,184,104,106,157,74];
const here=new URL('./',import.meta.url);
const read=u=>JSON.parse(readFileSync(u,'utf8'));
const files=new Map();
const ids=new Set();
for(const w of worlds) {
  const top=read(new URL('../plane-world-'+w+'.json',here));
  const stage=read(new URL('world-'+w+'.json',here));
  files.set('raw-top'+w,top);
  files.set('raw-st'+w,stage);
  for(const [kind,suffix] of [['deep','physical'],['next','next-support']]){
    const file=new URL('world-'+w+'-'+suffix+'.json',here);
    if(existsSync(file))files.set('raw-'+kind+w,read(file));
  }
  for(const row of top.results)for(const k of row.keys)ids.add(k);
  for(const group of (files.get('raw-deep'+w)?.results??[])){
    for(const row of group.checked)for(const k of row.keys)ids.add(k);
  }
}
const lane=new URL('../../../',here),bare=new URL('../../../../../',lane);
const t=mkdtempSync(join(tmpdir(),'w102-signed33-physical-'));
try{
  if(!process.env.W102_NATIVE_59984){
    const bankDir=new URL('template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/',bare);
    const bank=join(t,'rows.bin');
    execFileSync('python3',[fileURLToPath(new URL('decode-native-59984.py',bankDir)),fileURLToPath(new URL('native-59984-physical.json',bankDir)),bank]);
    process.env.W102_NATIVE_59984=bank;
  }
  const {g,flags,bank,negative}=prepareRoot([...ids].map(k=>k.split(':').map(Number)));
  const fromLane=p=>read(new URL(p,lane));
  const sources=[fromLane('complete.json').signed_inference.representatives,
    fromLane('third/first-26-complete.json').additional_orbits,fromLane('third/signed-after-26-638208.json').further_absolute,
    fromLane('bare-forest/conditional-d33-18.json').consequences.map(r=>r.remaining),
    fromLane('bare-forest/conditional-native-binaries.json').new_orbits.map(r=>r.forbidden)];
  for(const entries of sources)for(const [d,t]of entries)for(const a of [d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){
    const i=a*g.N+t;negative[i>>3]|=1<<(i&7);
  }
  assert.equal(sha(flags),'794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954');
  assert.equal(sha(negative),'fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c');
  const E={...g,flags,negative,m:new Map(bank.map(q=>[q.support+':'+q.id,q.cells])),
    f:{directPhysical:ops.direct,auditDirect:ops.audit,localLineFlags:ops.local,verifyMarkedLeaf},need:assert.ok};
  const get=k=>files.get(k);
  console.log(JSON.stringify(replay(E,worlds,get)));
}finally{rmSync(t,{recursive:true,force:true});}

function replay(E,worlds,load){
const {N,F,flags,rep,opp,sub,add,D,negative,m,f,need}=E;const iseq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),res=[];const id=s=>s.join('/');const primary=m.get('7:1351');function replayRow(row){if(row.physical.status==='bounded'&&row.intersection?.status==='bounded')return null;const h=[primary,m.get(row.keys[2]),m.get(row.keys[1]),...row.keys.slice(3).map(k=>m.get(k))];need(h.every(x=>x?.length===13),'missing exact native table');const ids=[],idx=j=>{if(!Number.isInteger(j)||j<0||j>=F)throw Error('invalid global fragment '+j);let n=ids.indexOf(j);if(n<0){n=ids.length;ids.push(j)}return n};const direct=row.physical.status==='join_contradiction';let proof;if(direct)proof={...row.physical.proof,fragment:idx(row.physical.proof.fragment)};else{need(row.intersection.status==='excluded','incorrect physical status');proof={...row.intersection,trace:row.intersection.trace.map(orig=>{const q=[...orig];q[1]=idx(q[1]);if(q[0].startsWith('cross_')){q[2]=idx(q[2]);if(q[0]==='cross_physical')q[9]=idx(q[9]);}return q})};}const G={N,F:ids.length,rep,opp,sub,add,D};let b=new Uint8Array(N*ids.length);ids.forEach((p,i)=>b.set(flags.subarray(p*N,(p+1)*N),i*N));const stop=direct?h.length-1:h.length;for(let k=2;k<=stop;k++){const tables=h.slice(0,k),z=f.directPhysical(G,b,tables);need(z.status==='bounded','unexpected earlier direct rejection on referenced fragments');b=f.localLineFlags(G,b,tables,z.strengthened).flags;}if(direct){const n=f.auditDirect(G,b,h,proof);need(n===row.physical.checked,'direct replay count');return {kind:'direct',joins:n,forced:0};}const pos=Array.from({length:ids.length},(_,i)=>{const a=[];for(let x=0;x<N;x++)if(b[i*N+x]===1)a.push(x);return a});const base=D.slice();for(const T of h.slice(2))for(const [d,t]of T){need(base[d]<0||base[d]===t,'fixed conflict');base[d]=base[opp[d]]=t}const z=f.verifyMarkedLeaf({G,bare:b,positives:pos,primary,secondary:h[1],baseDefects:base,p1Outside:new Set,negative},proof);need(iseq(z,row.replay),'wrong physical witness metrics');return {kind:'intersection',joins:z.joins,forced:z.extra_inferred_lines};}
for(const w of worlds){const top=load('raw-top'+w),cases=load('raw-st'+w).cases,rows=(load('raw-deep'+w)?.results??[]),next=load('raw-next'+w)?.cases??[];const all={world:w,pairs:top.results.length,intersection:0,direct:0,joins:0,forced:0,initial_survivors:[],later_complete:[]};function test(row){const p=replayRow(row);if(!p)return true;all[p.kind]++;all.joins+=p.joins;all.forced+=p.forced;return false;}const mid=top.results.filter(test).map(q=>id(q.keys));need(iseq(mid,top.open.map(k=>id([top.results[0].keys[0],k,top.results[0].keys[2]]))),'top open');need(iseq([...mid].sort(),cases.map(q=>id(q.keys)).sort()),'initial native support coverage');for(const c of cases){const ds=c.direct.filter(x=>x.record.status==='no_direct_contradiction').map(x=>id(x.keys));const group=rows.filter(x=>id(x.keys)===id(c.keys));if(!ds.length){need(!group.length,'unexpected evidence');continue;}need(group.length===1,'missing repeated geometric certificate');const group0=group[0];need(iseq(ds,group0.checked.map(x=>id(x.keys))),'further expected keys');const open=group0.checked.filter(test).map(q=>id(q.keys));need(iseq(open,group0.open.map(k=>id([...c.keys,k]))),'additional open');all.initial_survivors.push(...open);}for(const c of next){need(c.candidate_tables.length===c.direct.length,'deep coverage count');need(c.direct.every(x=>x.record.status!=='no_direct_contradiction'),'unverified later leaf');all.later_complete.push({keys:id(c.keys),mark:c.mandated,options:c.direct.length});}need(iseq(all.initial_survivors.sort(),all.later_complete.map(v=>v.keys).sort()),'remaining prefix unresolved');res.push(all);}return res;
}
