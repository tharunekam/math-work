import fs from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {join,dirname,resolve} from 'node:path';
import {prepare,propagatePoint} from '../../screen-bare-p1.mjs';
import {signedPhysicalProjection as project} from '../../project-conditional-signed-sixflat-flags.mjs';
import {implicationPropagation} from '../../ambient-no21/screen.mjs';
import {signedPlaneFrontier} from '../../aperiodic-signed-plane-frontier.mjs';
import {translatedFragmentScreen} from '../../../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {sampleNativeData} from '../../../../template-bank/joint-independent/global-cap/native-1553-marked-physical/verify-coordinate-28-point.mjs';
import {replayAmbientWitness} from '../../ambient-generation.mjs';
const read=p=>JSON.parse(fs.readFileSync(p)), sha=b=>createHash('sha256').update(b).digest('hex'),here=dirname(fileURLToPath(import.meta.url));
const [maskFile,out,fromText,toText]=process.argv.slice(2),from=Number(fromText),to=Number(toText),N=2187;
const c=prepare(),A=c.A,cat=read(resolve(here,'../../../conditional-39/signed-input-39.json')).catalogue;
const dbase=new Map(c.initial);
for(const d of [41,1141,1211])dbase.set(d,1170);
const opt=read(join(here,'optional-points-1170.json')),abs=Uint8Array.from(fs.readFileSync(maskFile));
if(sha(abs)!=='f5d87a0a7ea5856f00161caddf08dd8f45179ba04731704cffee89114b18a24b')throw Error('conditional mask');
for(const round of opt.rounds)for(const {x} of round.rejected)for(let i=1;i<opt.mandatory.length;i++)for(let j=0;j<i;j++){
 const a=opt.mandatory[i],b=opt.mandatory[j],d=A.axis(a,b),t=A.plus(x,A.plus(a,b));
 for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]]){const z=e*N+t;abs[z>>3]|=1<<(z&7);}
}
if(sha(abs)!==opt.signed_mask_sha256)throw Error('strengthened mask');
const h0=project({graph:{A},original:c.initial},{F:Uint8Array.from(c.physical),fr:c.fragments},[[41,1170]]);
if(sha(h0.flags)!=='d1a75acc60f6a2901e1da38af2ef5f6451165b9f35016d6a2f1b097ae20267b5')throw Error('conditional flags');
for(const round of opt.rounds)for(const {x} of round.rejected)h0.flags[2*N+x]=2;
const edges=new Map(),add=(x,y)=>{if(!edges.has(x))edges.set(x,[]);const ys=edges.get(x);if(!ys.includes(y))ys.push(y);};
const horn=read(resolve(here,'../../../../template-bank/joint-independent/global-cap/unique-native-gluing/complete-native-implications.json'));
const raw=inflateSync(Buffer.from(horn.groups_zlib_base64,'base64'));
if(sha(raw)!=='ac1663f2a26311823093021030bdd250036daf0cf31c20d0414f17753091bfab')throw Error('native signed Horn edges');
for(const [x,,ys] of JSON.parse(raw))for(const y of ys)add(x,y);
for(const [x,ys]of read(resolve(here,'../signed-gluing/complete-census-636579.json')).edges)for(const y of ys)add(x,y);
const propagate=implicationPropagation(propagatePoint,edges);
const pack=read(join(here,'complete-native-p1-D41-1170.json')), domain=read(join(here,'native-29-remaining.json')).remaining,eligible=new Set(domain.map(([v,id])=>id+':'+v));
const clauses=new Map();
for(const f of ['native4662-bare-signed-clauses-001.json','native4662-bare-signed-clauses-002.json'])
 for(const v of read(join(here,f)).rows)clauses.set(v.cells.join(','),v);
if(pack.rows.length!==64||!Number.isInteger(from)||!Number.isInteger(to)||from<0||to>64||to<=from)throw Error('range');
const results=[];
for(const q of pack.rows.slice(from,to)){
 if(!eligible.has(q.id+':'+q.t))throw Error('unknown native root');
 const model=sampleNativeData(cat,[[29,q.id]]).hosts[0];
 if(model.cells.find(([d])=>d===1380)[1]!==q.t)throw Error('native signed table');
 const h=project({graph:{A},original:dbase},{F:Uint8Array.from(h0.flags),fr:c.fragments.map((r,i)=>[r[0],h0.rows[i],r[2]])},model.cells);
 if(h.conflicts.length||JSON.stringify(h.rows[2])!==JSON.stringify(q.required))throw Error('initial signed projection');
 const flags=Uint8Array.from(h.flags.subarray(2*N,3*N),x=>x===2?0:1),D=new Map(dbase);
 if(flags.reduce((a,b)=>a+b)!==q.allowed)throw Error('admissible plane domain');
 for(const [d,t]of model.cells)D.set(d,t);
 const glue=translatedFragmentScreen(c.fragments.map((r,i)=>[r[0],h.rows[i],r[2]]),h.flags);
 const queue=[[]];let physical=0,joins=0;
 for(const expected of q.nodes){
  const path=queue.pop();if(JSON.stringify(path)!==JSON.stringify(expected.path))throw Error('coverage');
  const end=expected.end,cls=[];
  if(Array.isArray(end)&&end[0]==='verified-ambient-clause'){
   const x=clauses.get(end[1].join(','));if(!x)throw Error('missing upper geometric clause');
   const hypothesis=new Map(c.initial);for(const [d,t]of x.signs)for(const v of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])hypothesis.set(v,t);
   replayAmbientWitness(A,[...hypothesis],x.witness);cls.push(x);
  }
  const probe=(coord,signs)=>{
   if(end?.[0]!=='ambient-overflow')return {witnesses:[]};
   const r=replayAmbientWitness(coord,signs,end[1]);physical++;joins+=r.signed_steps;
   return {witnesses:[end[1]]};
  };
  const ctx={A,initial:D,allowed:flags,absolute:abs,glue,propagate,clauses:cls,probe};
  const [actual]=signedPlaneFrontier(ctx,{signs:[],points:h.rows[2]},[path],1).nodes;
  if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('geometric replay failed '+q.id+' at '+JSON.stringify(path));
  if(actual.options)for(const t of [...actual.options].reverse())queue.push([...path,[actual.axis,t]]);
  if(actual.end==='complete-internal-pair-table')throw Error('valid plane');
 }
 if(queue.length||q.pending.length)throw Error('unclosed root');
 results.push({id:q.id,D1380:q.t,nodes:q.nodes.length,physical,joins});
 fs.writeFileSync(out,JSON.stringify({from,to,rows:results})+'\n');console.log(q.id,q.nodes.length,'verified');
 global.gc?.();
}
