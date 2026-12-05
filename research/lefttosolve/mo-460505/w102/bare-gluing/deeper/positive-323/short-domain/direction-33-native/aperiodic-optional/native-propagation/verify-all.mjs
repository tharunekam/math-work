import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {inputs,testP1Self} from '../search-optional.mjs';
import {checkOptional} from '../verify-optional.mjs';
import {rebuildNativeRows} from '../../../../template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs';
const json=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');
function put(G,b,d,t){for(const a of [d,G.rep[G.add(d,t)],G.rep[G.sub(d,t)]]){const j=G.N*a+t;b[j>>3]|=1<<(j&7);}}
function pop(b){let k=0;for(let t of b)while(t){t&=t-1;k++;}return k;}
export function projectNativeP1(data){const {G,catalogue,bms,prior,evidence,masks,previous,mandatory,rebuild}=data,{N,rep,add,sub}=G,ap=new Set(mandatory),outs=[],models=[],fresh=[],total=Uint8Array.from(previous),has=(b,d,t)=>Boolean((b[(N*d+t)>>3]>>((N*d+t)&7))&1),ins=(b,d,t)=>{let i=N*d+t;b[i>>3]|=1<<(i&7);};
 for(let j=0;j<2;j++){
  const r=evidence[j],p=prior.models[j],cut=new Set([...r.negative,...r.physical].map(t=>t[0]+'/'+t[1]));
  const bm=p.updated_original_domains.map(row=>Uint8Array.from(Buffer.from(row[2],'base64'))),possible=new Uint8Array(previous.length),tally=Array(36).fill(0),old=p.updated_original_domains.map((v,i)=>({...bms[i],survivor_bitmap:v[2]}));
  rebuild(catalogue,old,Array.from({length:36},()=>new Set()),v=>{if(cut.has(v.support+'/'+v.id)){const i=v.id-1;bm[v.support][i>>3]&=255-(1<<(i&7));return;}tally[v.support]++;for(const [d,t]of v.cells)ins(possible,d,t);});
  if(tally.reduce((a,b)=>a+b,0)!==p.retained-cut.size)throw Error('Non-canonical host ID');
  models.push({primary:r.primary,removed:cut.size,updated_domains:bm.map((b,i)=>[i,tally[i],Buffer.from(b).toString('base64')]),retained:tally.reduce((a,b)=>a+b,0)});outs.push(possible);
 }
 for(let d=1;d<N;d++)if(rep[d]===d)for(let t=1;t<N;t++)if(!has(previous,d,t)){
  const x=rep[add(d,t)],y=rep[sub(d,t)],h=rep[t];if(h===d||d!==Math.min(d,x,y))continue;
  const native=[d,x,y,h].some(u=>ap.has(u));
  const no=masks.map((b,i)=>has(b,d,t)?'signed':native&&!has(outs[i],d,t)?'unsupported_native':null);
  if(no.every(Boolean)){fresh.push([d,t,...no]);for(const a of[d,x,y])ins(total,a,t);}
 }
 return {models,fresh,total};
}

export function nativeTable(emit,k,previous,old,catalogue){
 const m=previous.models.find(x=>x.primary===k),items=old.map((r,i)=>({...r,survivor_bitmap:m.updated_original_domains[i][2]}));
 return rebuildNativeRows(catalogue,items,Array.from({length:36},()=>new Set()),emit);
}
export function verifyPrimary(k,optional,prior,old,catalogue){
 const reference=json('./primary-'+k+'.json'),E=inputs(k),m=prior.models.find(m=>m.primary===k),N=E.G.N,rr=optional.results.find(t=>t.primary===k);
 const pre=E.negative.slice(),exterior=[...rr.self_proofs,...rr.gluing_proofs].map(r=>r[0]).sort((a,b)=>a-b);
 assert.deepEqual(exterior,reference.extra_exterior);
 for(const z of exterior){assert.equal(E.bare[2*N+z],0);E.bare[2*N+z]=2;E.p1Outside.add(z);
  const P=E.positives[2];for(let i=1;i<P.length;i++)for(let j=0;j<i;j++)put(E.G,E.negative,E.G.rep[E.G.sub(P[i],P[j])],E.G.add(z,E.G.add(P[i],P[j])));
 }
 for(const [d,t] of optional.consequences.new_signed_families)put(E.G,E.negative,d,t);
 assert.equal(hash(E.negative),reference.mask_sha256);
 const hits=[],neg=[],hist={};let bounded=0,skipped=0;
 nativeTable(r=>{
  if(r.support===7||r.support===19){skipped++;return;}
  const f=r.cells.find(([d,t])=>{const j=N*d+t;return (E.negative[j>>3]>>(j&7))&1;});
  if(f){neg.push([r.support,r.id,...f]);return;}
  const leaf=testP1Self(E,r.cells,null);
  if(leaf.result==='excluded')hits.push([r.support,r.id,leaf,checkOptional(E,r.cells,leaf)]);
  else {bounded++;hist[leaf.positive]=(hist[leaf.positive]||0)+1;}
 },k,prior,old,catalogue);
 assert.deepEqual([neg,hits,skipped,bounded,hist,m.retained],[reference.negative,reference.physical,reference.skipped,reference.bounded,reference.bounded_points_histogram,reference.input]);
 return {E,pre,reference};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const ks=[1660,1664],optional=json('../optional-census.json'),p=json('../../after-reduced-signed-clauses-all-native.json'),
 bms=json('../../../../template-bank/joint-independent/global-cap/native-36-original-survivor-bitmaps.json').supports,
 catalogue=json('../../fixed-host-quotient.json').catalogue,final=json('./signed-domain.json'),partial=ks.map(k=>verifyPrimary(k,optional,p,bms,catalogue));
 const G=partial[0].E.G,prior=Uint8Array.from(partial[0].pre,(v,i)=>v&partial[1].pre[i]);
 for(const [d,t] of optional.consequences.new_signed_families)put(G,prior,d,t);
 assert.equal(hash(prior),final.input);assert.equal(pop(prior),final.baseline);
 const compulsory=new Set(),D=partial[0].E.baseDefects;
 for(let d=1;d<G.N;d++)if(d===G.rep[d]&&D[d]>0)for(const a of [d,G.rep[D[d]],G.rep[G.add(d,D[d])],G.rep[G.sub(d,D[d])]])compulsory.add(a);
 assert.deepEqual([...compulsory].sort((a,b)=>a-b),final.native_projective_axes);
 const found=projectNativeP1({G,catalogue,bms,prior:p,evidence:partial.map(x=>x.reference),masks:partial.map(x=>x.E.negative),previous:prior,mandatory:[...compulsory],rebuild:rebuildNativeRows});
 assert.deepEqual(found.models,final.models);assert.deepEqual(found.fresh,final.fresh);assert.equal(pop(found.total),final.total);assert.equal(hash(found.total),final.sha256);
 console.log(JSON.stringify({primary_domains:found.models.map(m=>m.retained),new_signed_orbits:found.fresh.length,conditional_signed_cells:final.total,sha256:final.sha256}));
}
