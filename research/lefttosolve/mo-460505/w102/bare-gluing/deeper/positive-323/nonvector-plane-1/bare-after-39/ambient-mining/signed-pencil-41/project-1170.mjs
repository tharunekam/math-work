import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {inflateSync,deflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {prepare} from '../../screen-bare-p1.mjs';
import {signedPhysicalProjection} from '../../project-conditional-signed-sixflat-flags.mjs';
import {rebuildScopedNativeTables} from '../../../../template-bank/joint-independent/global-cap/rebuild-scoped-native-tables.mjs';
import {sampleNativeData} from '../../../../template-bank/joint-independent/global-cap/native-1553-marked-physical/verify-coordinate-28-point.mjs';

if(typeof Uint8Array.fromBase64!=='function') Object.defineProperty(Uint8Array,'fromBase64',{value:s=>new Uint8Array(Buffer.from(s,'base64'))});
const [nativeFile,work]=process.argv.slice(2),here=dirname(fileURLToPath(import.meta.url));
if(!work)throw Error('Expected 638148-global-native-snapshot and output directory');
const N=2187,sha=b=>createHash('sha256').update(b).digest('hex'),q=JSON.parse(readFileSync(nativeFile));
const requireValue=(v,m)=>{if(!v)throw Error(m);},c=prepare(),{A}=c;
const get=(buf,d,t)=>{const code=N*d+t;return (buf[code>>3]>>(code&7))&1;};
const put=(buf,d,t)=>{const code=N*d+t;buf[code>>3]|=1<<(code&7);};
const mask=inflateSync(Buffer.from(q.global_zlib_base64,'base64'));
requireValue(q.final_native_rows===59987&&sha(mask)==='956a754fee963bbf01c4795194cee9f7db2570009b4dff1a2ea230b5ddf9c7ae','unexpected bare native and physical universe');
const bare=Buffer.from(mask);
const arms=(d,t)=>[...new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])];
const h=signedPhysicalProjection({graph:{A},original:c.initial},{F:Uint8Array.from(c.physical),fr:c.fragments},[[41,1170]]);
requireValue(!h.conflicts.length&&h.rows[2].length===17&&h.flags[2*N+21]===2,'fixed physical projection changed');
for(let k=0;k<h.rows.length;k++){
 const row=h.rows[k],out=[];
 for(let z=0;z<N;z++)if(h.flags[k*N+z]===2)out.push(z);
 for(let i=1;i<row.length;i++)for(let j=0;j<i;j++){
  const x=row[i],y=row[j],d=A.axis(x,y),pair=A.plus(x,y);
  for(const z of out){const t=A.plus(pair,z);if(get(mask,d,t))continue;
   put(mask,d,t);put(mask,A.rep[A.plus(d,t)],t);put(mask,A.rep[A.minus(d,t)],t);
  }
 }
}
const closureMask=Buffer.from(mask),p1=new Map(c.initial);for(const d of arms(41,1170))p1.set(d,1170);
const nonshort=new Set();for(const [d,t] of p1)if(t){nonshort.add(d);nonshort.add(A.rep[t]);}
for(let d=1;d<N;d++)if(A.rep[d]===d)for(let t=0;t<N;t++){
 if(get(mask,d,t))continue;
 const a=arms(d,t);
 if((t&&p1.get(A.rep[t])===0)||(!t&&nonshort.has(d))||a.some(e=>p1.has(e)&&p1.get(e)!==t))for(const e of a)put(mask,e,t);
}
function bits(mask){let n=0;for(const v of mask){let u=v;while(u){u&=u-1;n++;}}return n;}
const inp=JSON.parse(readFileSync(join(here,'../../../conditional-39/signed-input-39.json')));
const g=sampleNativeData(inp.catalogue,[]),hosts=rebuildScopedNativeTables(g,inp.catalogue,q.signed_domains),roots=new Set([...arms(41,1170),A.rep[1170]]);
const carrierIndex=g.initial.findIndex(s=>[...s.axes,s.hole].includes(1380));
const forty=JSON.parse(readFileSync(join(here,'../../ambient-no21/d41-1170-physical-refinement.json'))).remaining_roots;
const active=[],potential=new Set(),nativeRoot=[],obstructions=[],reasons={};
for(let u=0;u<hosts.length;u++){
 let kept=0;const rowids=[];
 for(const h0 of hosts[u]){
  const reason=h0.cells.find(([d,t])=>get(mask,d,t));
  if(reason){reasons.signed_cell=(reasons.signed_cell??0)+1;continue;}
  const carries=h0.cells.some(([d,t])=>d===41&&t===1170);
  if(h0.space.some(d=>roots.has(d))&&!carries){reasons.nonshort_host_conflict=(reasons.nonshort_host_conflict??0)+1;continue;}
  if(carries)nativeRoot.push([u,h0.id]);
  if(u===carrierIndex)potential.add(h0.cells.find(([d])=>d===1380)[1]);
  kept++;rowids.push(h0.id);
 }
 active.push([u,kept,rowids]);
}
const candidate=forty.filter(t=>potential.has(t)),nativeAfter=active.reduce((a,r)=>a+r[1],0);
requireValue(carrierIndex>=0&&g.initial[carrierIndex].hole===1380&&hosts.flat().length===59987,'D1380 is not the pinned native hole');
mkdirSync(work,{recursive:true});
writeFileSync(join(work,'forbidden.bin'),mask);writeFileSync(join(work,'fragments.txt'),h.rows.map((r,k)=>[k,r.length,...r].join(' ')).join('\n')+'\n');
const record={specimen:323,primary:[41,1170],native_baseline:59987,bare_signed:bits(bare),bare_sha256:sha(bare),conditional_positive_cells:h.newPositive.length,conditional_new_exterior:h.newNegative.length,conditional_physical_sha256:sha(h.flags),closure_signed:bits(closureMask),closure_sha256:sha(closureMask),complete_signed:bits(mask),signed_sha256:sha(mask),native_candidate_rows:nativeAfter,eliminated_by_reason:reasons,possible_native_1170_hosts:nativeRoot,empty_supports:active.filter(s=>s[1]===0).map(s=>s[0]),native_1380_carrier:carrierIndex,initial_1380_frontier:forty,signed_1380_frontier:candidate,native_root_domains:active};
writeFileSync(join(work,'conditional-1170-native.json'),JSON.stringify(record)+'\n');
console.log(JSON.stringify({...record,native_root_domains:undefined,possible_native_1170_hosts:nativeRoot.length}));
