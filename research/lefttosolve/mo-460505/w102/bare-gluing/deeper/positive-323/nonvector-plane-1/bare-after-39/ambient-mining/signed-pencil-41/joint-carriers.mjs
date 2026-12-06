import {readFileSync} from 'node:fs';
import {join,resolve,dirname} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {prepareAmbientContext} from '../../ambient-no21/screen.mjs';
import {signedPhysicalProjection} from '../../project-conditional-signed-sixflat-flags.mjs';
import {rebuildScopedNativeTables} from '../../../../template-bank/joint-independent/global-cap/rebuild-scoped-native-tables.mjs';
import {sampleNativeData} from '../../../../template-bank/joint-independent/global-cap/native-1553-marked-physical/verify-coordinate-28-point.mjs';

if(typeof Uint8Array.fromBase64!=='function')Object.defineProperty(Uint8Array,'fromBase64',{value:s=>new Uint8Array(Buffer.from(s,'base64'))});
const here=dirname(fileURLToPath(import.meta.url)),read=p=>JSON.parse(readFileSync(p)),local=p=>read(join(here,p)),sha=b=>createHash('sha256').update(b).digest('hex');
export function preparePairModels(study,originalMask,conditionalMask,templatesFile){
 const N=2187,{geometry:c,context}=prepareAmbientContext(study,originalMask),A=c.A,templates=readFileSync(templatesFile,'utf8').trim().split('\n').map(x=>x.split(/\s+/).map(Number));
 const nativeDir=resolve(here,'../../../../template-bank/joint-independent/global-cap');
 const corpus=read(join(nativeDir,'native-36-after-seven-fragment-obstructions.json')),cat=read(resolve(here,'../../../conditional-39/signed-input-39.json')).catalogue;
 const all=rebuildScopedNativeTables(sampleNativeData(cat,[]),cat,corpus.signed_domains),possible=local('native-29-remaining.json').remaining;
 const ns=new Map(all[29].map(r=>[r.id,r])),na=possible.map(([t,id])=>({id,t,cells:ns.get(id).cells}));
 if(corpus.final_native_rows!==59987||na.length!==64)throw Error('native input differs');
 const eligible=new Set(local('positive-pair-host-screen.json').kept.map(r=>r.join('/'))),nv=[];
 const ax=Array.from({length:26},(_,i)=>i+1).filter(d=>A.rep[d]===d);
 for(const h of local('nonnative-1170-carriers.json').nonnative_hosts){
  const pts=[0];for(let i=1;i<27;i++){const j=i%3?1:i%9?3:9;pts.push(A.plus(pts[i-j],h.basis[j===1?0:j===3?1:2]));}
  const ds=ax.map(d=>A.rep[pts[d]]);
  for(const row of h.template_ids)if(eligible.has(h.rref_index+'/'+row))nv.push({id:[h.rref_index,row],cells:ds.map((d,i)=>[d,pts[templates[row][i]]])});
 }
 if(nv.length!==1227)throw Error('nonnative roster differs');
 const opt=local('optional-points-1170.json'),h=opt.mandatory,abs=Uint8Array.from(readFileSync(conditionalMask)),pointData=new Map(opt.remaining.map(q=>[q.x,{extra:q.extra,signs:q.signs.map(([d,t])=>[d,t])}]));
 if(sha(abs)!=='f5d87a0a7ea5856f00161caddf08dd8f45179ba04731704cffee89114b18a24b')throw Error('wrong initial conditional signed mask');
 for(const row of opt.rounds)for(const{ x }of row.rejected)for(let i=1;i<h.length;i++)for(let j=0;j<i;j++){
 const d=A.axis(h[i],h[j]),t=A.plus(x,A.plus(h[i],h[j]));for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]]){const k=e*N+t;abs[k>>3]|=1<<(k&7);}
 }
 if(sha(abs)!==opt.signed_mask_sha256)throw Error('optional point propagation differs');
 const inDomain=new Uint8Array(N);for(const r of opt.remaining)inDomain[r.x]=1;for(const x of h)inDomain[x]=1;
 const edges=new Map(),push=(a,b)=>{if(!edges.has(a))edges.set(a,[]);const vs=edges.get(a);if(!vs.includes(b))vs.push(b);};
 const im=read(join(nativeDir,'unique-native-gluing/complete-native-implications.json')),raw=inflateSync(Buffer.from(im.groups_zlib_base64,'base64'));
 if(sha(raw)!=='ac1663f2a26311823093021030bdd250036daf0cf31c20d0414f17753091bfab')throw Error('native signed implication graph differs');
 for(const [a,,ys]of JSON.parse(raw))for(const b of ys)push(a,b);
 for(const [a,ys]of read(join(study,'ambient-mining/signed-gluing/complete-census-636579.json')).edges)for(const b of ys)push(a,b);
 const canon=(d,t)=>Math.min(d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)])*N+t,cls=[],cb=new Map();
 const order=[...context.clauses.slice(-8453),...context.clauses.slice(0,-8453)];
 for(const row of order){const cs=row.cells.map(z=>canon(Math.floor(z/N),z%N));if(new Set(cs).size!==cs.length)throw Error('duplicate signed clause');const k=cls.length;cls.push(cs);for(const a of cs){if(!cb.has(a))cb.set(a,[]);cb.get(a).push(k);}}
 const projected=signedPhysicalProjection({graph:{A},original:c.initial},{F:Uint8Array.from(c.physical),fr:c.fragments},[[41,1170]]);
 if(sha(projected.flags)!=='d1a75acc60f6a2901e1da38af2ef5f6451165b9f35016d6a2f1b097ae20267b5')throw Error('wrong mandatory physical context');
 for(const row of opt.rounds)for(const {x}of row.rejected)projected.flags[2*N+x]=2;
 return {A,N,na,nv,pointData,abs,h,inDomain,edges,canon,cls,cb,initial:[...c.initial,[41,1170]],projected,context,geometry:c};
}
export function screenModelPair(g,rows){
 const {A,N,pointData,abs,h,inDomain,edges,canon,cls,cb}=g;
 const D=new Map(),queue=[],codes=new Set(),long=new Set(),spaces=rows.map(r=>new Set(r.cells.map(q=>q[0])));
 let bad=null;
 if(rows.length===2){
  const inter=[...spaces[0]].filter(x=>spaces[1].has(x));if(inter.length>1)return {end:['nine-point-vector-intersection',inter]};
  if(inter.length&&rows.some(r=>r.cells.find(q=>q[0]===inter[0])[1]!==0))return {end:['nonshort-vector-intersection',inter[0]]};
 }
 function feed(d,t){
  if(bad)return;const axis=[...new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])],code=canon(d,t);
  if(codes.has(code))return;const sign=[d,t];if(t===d||t===A.neg[d]||(!t&&long.has(d))||(t&&D.get(A.rep[t])===0)){bad=['invalid-signed-choice',sign];return;}
  for(const e of axis){if(D.has(e)&&D.get(e)!==t){bad=['signed-clash',e,D.get(e),t];return;}if((abs[(e*N+t)>>3]>>((e*N+t)&7))&1){bad=['conditional-absolute',e,t];return;}}
  for(let i=0;i<rows.length;i++){const S=spaces[i];if(t&&[...axis,A.rep[t]].some(e=>S.has(e))&&!axis.every(e=>S.has(e))){bad=['long-vector-support',i,sign];return;}}
  for(const e of axis){D.set(e,t);if(t)long.add(e);}if(t)long.add(A.rep[t]);codes.add(code);queue.push(code);
 }
 for(const [d,t]of g.initial)feed(d,t);for(const r of rows)for(const [d,t]of r.cells)feed(d,t);
 let qi=0;function implications(){while(qi<queue.length&&!bad){const key=queue[qi++];for(const e of edges.get(key)||[])feed(Math.floor(e/N),e%N);for(const k of cb.get(key)||[])if(cls[k].every(e=>codes.has(e))){bad=['signed-clause',k];break;}}}
 implications();if(bad)return {end:bad};
 const pts=h.slice(),inside=new Set(pts),joins=[],source=[];
 function include(z,why){if(bad||inside.has(z))return;if(!inDomain[z]){bad=['exterior',z,why];return;}inside.add(z);pts.push(z);joins.push([z,why]);if(pts.length>=28){bad=['capacity',28];return;}source.push(z);}
 do{const lastSize=pts.length,lastN=D.size;
  for(let i=1;i<pts.length&&!bad;i++)for(let j=0;j<i&&!bad;j++){const x=pts[i],y=pts[j],d=A.axis(x,y),t=D.get(d);if(t!==undefined)include(A.minus(t,A.plus(x,y)),['line',x,y,d,t]);}
  for(let q=0;q<source.length&&!bad;q++){const z=source[q],cond=pointData.get(z);if(!cond)continue;for(const v of cond.extra)include(v,['optional',z]);for(const [d,t]of cond.signs)feed(d,t);}
  source.length=0;implications();if(bad||lastSize===pts.length&&lastN===D.size)break;
 }while(true);return {end:bad,pts,joins,nSigns:D.size};
}
export function replayNativeRow(g,nativeId){
 const q=local('first-joint-77184.json'),n=g.na.find(x=>x.id===nativeId),r=q.native_rows.find(x=>x.native_id===nativeId);
 if(!n||!r||r.D1380!==n.t||screenModelPair(g,[n]).end)throw Error('missing native row');
 const models=new Map(g.nv.map(h=>[h.id.join('/'),h])),kept=[],raw=Buffer.from(r.status_u16le_base64,'base64');
 if(raw.length!==2412)throw Error('wrong joint row width');
 for(const [i,id]of q.nonnative_order.entries()){
   const h=models.get(id.join('/')),out=screenModelPair(g,[n,h]),end=out.end;
   let value=0;if(end?.[0]==='exterior')value=1+end[1];else if(end?.[0]==='nonshort-vector-intersection')value=2188+end[1];else if(end?.[0]==='capacity')value=4375;else if(end)throw Error('unexpected new root rejection '+JSON.stringify(end));
   if(raw.readUInt16LE(2*i)!==value)throw Error('joint witness differs at '+id.join('/'));
   if(!end)kept.push(h);
 }
 return {native:n,kept};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){
 const [study,frozen,conditional,templates,idx]=process.argv.slice(2),g=preparePairModels(study,frozen,conditional,templates),packed=local('first-joint-77184.json');
 const singles=g.nv.map(r=>[r.id,screenModelPair(g,[r]).end]).filter(q=>q[1]);
 if(JSON.stringify(singles)!==JSON.stringify(packed.first_nonnative_signed_rejections))throw Error('single carrier proof differs');
 let surviving=0,rows=0;for(const n of g.na)if(idx===undefined||n.id===Number(idx)){surviving+=replayNativeRow(g,n.id).kept.length;rows++;}
 if(!rows||idx===undefined&&(rows!==64||surviving!==52676))throw Error('wrong aggregate output');console.log(JSON.stringify({native_rows:rows,surviving_pairings:surviving}));
}
