import {readFileSync,writeFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {prepareAmbientContext} from '../../ambient-no21/screen.mjs';
import {signedPhysicalProjection} from '../../project-conditional-signed-sixflat-flags.mjs';
import {translatedFragmentScreen} from '../../../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {rebuildScopedNativeTables} from '../../../../template-bank/joint-independent/global-cap/rebuild-scoped-native-tables.mjs';
import {sampleNativeData} from '../../../../template-bank/joint-independent/global-cap/native-1553-marked-physical/verify-coordinate-28-point.mjs';
if(typeof Uint8Array.fromBase64!=='function')Object.defineProperty(Uint8Array,'fromBase64',{value:s=>new Uint8Array(Buffer.from(s,'base64'))});
function evaluateNewModel(c,h,fixed,entries,options = {}) {
 const A=c.ctx.A,N=2187,D=new Int16Array(N).fill(-1),occur=Array.from({length:N},()=>[]),inside=new Uint8Array(N);
 for(const [e,t]of fixed)D[e]=t;
 for(const [k,P]of h.rows.entries()){const dirs=new Set();for(let i=1;i<P.length;i++)for(let j=0;j<i;j++)dirs.add(A.axis(P[i],P[j]));for(const e of dirs)occur[e].push(k);}
 const result=[];
 for(const entry of entries){const newdirs=[];let proof=null;for(const [d,t]of entry.cells){if(D[d]===-1){D[d]=t;newdirs.push(d);}else if(D[d]!==t){proof={end:['fixed-signed-conflict',d,D[d],t]};break;}}
 if(!proof){const touched=new Set(newdirs.flatMap(d=>occur[d]));for(const k of touched){
   const P=h.rows[k].slice(),n0=P.length,ops=[];inside.fill(0);for(const x of P)inside[x]=1;
   for(let i=1;i<P.length&&!proof;i++)for(let j=0;j<i;j++){const x=P[i],y=P[j],e=A.axis(x,y),t=D[e];if(t<0||i<n0&&!newdirs.includes(e))continue;
    const z=A.minus(t,A.plus(x,y));if(inside[z])continue;ops.push([x,y,z,e,t]);if(h.flags[N*k+z]===2){proof={k,ops,end:['exterior',z]};break;}
    P.push(z);inside[z]=1;if(P.length>=28){proof={k,ops,end:['capacity',28]};break;}
   }
   if(proof)break;
 }}
 for(const d of newdirs)D[d]=-1;result.push({id:entry.id,end:proof});}
 return result;
}
const [study,baseline,primaryMask,rosterFile,out]=process.argv.slice(2),here=dirname(fileURLToPath(import.meta.url)),N=2187;
const read=p=>JSON.parse(readFileSync(p)),sha=b=>createHash('sha256').update(b).digest('hex');
const {context,geometry:c}=prepareAmbientContext(study,baseline),A=c.A,rec=read(join(here,'optional-points-1170.json')),summary=read(join(here,'conditional-1170-native-summary.json')),fixed=new Set([41,1141,1211,A.rep[1170]]);
const root=new Map(c.initial);for(const e of [41,1141,1211])root.set(e,1170);
const h=signedPhysicalProjection({graph:{A},original:c.initial},{F:Uint8Array.from(c.physical),fr:c.fragments},[[41,1170]]),P=h.rows[2],baselineBits=Uint8Array.from(readFileSync(primaryMask)),mask=baselineBits.slice(),get=(m,d,t)=>(m[(d*N+t)>>3]>>((d*N+t)&7))&1;
for(const round of rec.rounds)for(const r of round.rejected){h.flags[2*N+r.x]=2;for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){
 const d=A.axis(P[i],P[j]),t=A.plus(r.x,A.plus(P[i],P[j]));for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]]){const k=e*N+t;mask[k>>3]|=1<<(k&7);}
}}
if(sha(mask)!==rec.signed_mask_sha256||sha(baselineBits)!==summary.signed_sha256||sha(h.flags.subarray(2*N,3*N))!==rec.exteriors_sha256)throw Error('named conditional input differs');
const cat=read(join(here,'../../../conditional-39/signed-input-39.json')).catalogue,corpus=read(rosterFile);
if(corpus.final_native_rows!==59987||corpus.global_signed_sha256!=='956a754fee963bbf01c4795194cee9f7db2570009b4dff1a2ea230b5ddf9c7ae')throw Error('wrong original native bank');
const g=sampleNativeData(cat,[]),rows=rebuildScopedNativeTables(g,cat,corpus.signed_domains)[29];
if(g.initial[29].hole!==1380)throw Error('unrelated native pencil');
const glue=translatedFragmentScreen(c.fragments.map((r,k)=>[r[0],h.rows[k],r[2]]),h.flags),eligible=new Set(summary.signed_1380_frontier);
const starts=[],rejected=[],stage=[];
for(const r of rows){
 const t=r.cells.find(([d])=>d===1380)[1];
 if(!eligible.has(t)||r.cells.some(([d,t])=>get(baselineBits,d,t))||r.space.some(d=>fixed.has(d)))continue;
 starts.push([t,r.id]);
 const hit=r.cells.find(([d,t])=>get(mask,d,t));
 if(hit){rejected.push({t,row:r.id,end:['new-P1-exterior-pair',hit]});continue;}
 const D=new Map(root);for(const [e,s]of r.cells){if(D.has(e)&&D.get(e)!==s)throw Error('sign conflict');D.set(e,s);}
 const q=context.propagate(null,P,h.flags.subarray(2*N,3*N),mask,D,glue,A,()=>false);
 if(q.terminal)rejected.push({t,row:r.id,end:q.terminal,points:q.points,steps:q.steps,signs:q.signSteps});
 else stage.push({id:r.id,t,cells:r.cells});
}
const physical=evaluateNewModel({ctx:context},h,root,stage),blocked=new Set(physical.filter(q=>q.end).map(q=>q.id)),left=stage.filter(r=>!blocked.has(r.id)).map(r=>[r.t,r.id]);
const packet={specimen:323,primary:[41,1170],native_support:29,native_hole:1380,input:starts,p1_rejections:rejected,all_fragment_rejections:physical.filter(q=>q.end),remaining:left,remaining_totals:[...new Set(left.map(q=>q[0]))].sort((a,b)=>a-b)};
if(starts.length!==69||left.length!==64||packet.remaining_totals.length!==29)throw Error('unexpected census');
writeFileSync(out,JSON.stringify(packet)+'\n');console.log(JSON.stringify({input:starts.length,surviving_native: left.length,remaining_totals:packet.remaining_totals.length}));
