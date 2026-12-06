import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {prepareAmbientContext} from '../../ambient-no21/screen.mjs';
import {signedPhysicalProjection} from '../../project-conditional-signed-sixflat-flags.mjs';
import {translatedFragmentScreen} from '../../../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';

const [study,originalMask,conditionalMask,output]=process.argv.slice(2),N=2187;
if(!output)throw Error('Expected bare-after-39-directory, frozen 638103 mask, conditional 1509926 mask, and output JSON');
const {context,geometry:c}=prepareAmbientContext(study,originalMask),A=c.A,D=new Map(c.initial),mask=Uint8Array.from(readFileSync(conditionalMask));
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');
if(sha(mask)!=='f5d87a0a7ea5856f00161caddf08dd8f45179ba04731704cffee89114b18a24b')throw Error('changed conditional mask');
const h=signedPhysicalProjection({graph:{A},original:c.initial},{F:Uint8Array.from(c.physical),fr:c.fragments},[[41,1170]]);
for(const e of [41,1141,1211])D.set(e,1170);
const f=h.flags.subarray(2*N,3*N),P=h.rows[2],fixed=new Set(P);
const put=(d,t)=>{const k=d*N+t;mask[k>>3]|=1<<(k&7);};
let candidates=Array.from({length:N},(_,i)=>i).filter(x=>f[x]===0),positive=[];
const rounds=[];
for(let k=1;candidates.length;k++){
 const glue=translatedFragmentScreen(c.fragments.map((r,k)=>[r[0],h.rows[k],r[2]]),h.flags);
 const base=context.propagate(null,P,f,mask,D,glue,A,()=>false);
 if(base.terminal||base.points.length!==P.length||base.signSteps.length)throw Error('new mandatory-root outcome requires a separate certificate');
 const rejected=[];positive=[];
 for(const x of candidates){
  const q=context.propagate(x,P,f,mask,D,glue,A,()=>false);
  if(q.terminal)rejected.push({x,end:q.terminal,steps:q.steps.filter(s=>s[1][0]!=='base'),signs:q.signSteps});
  else positive.push({x,extra:q.points.filter(y=>y!==x&&!fixed.has(y)),signs:q.signSteps});
 }
 rounds.push({round:k,input:candidates.length,rejected,remaining:positive.length});
 if(!rejected.length)break;
 for(const {x}of rejected){if(f[x]!==0)throw Error('overlapping optional hypotheses');f[x]=2;
  for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){
   const d=A.axis(P[i],P[j]),t=A.plus(x,A.plus(P[i],P[j]));
   for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])put(e,t);
  }
 }
 candidates=positive.map(r=>r.x);
}
const packet={specimen:323,primary:[41,1170],plane:2,mandatory:P,rounds,remaining:positive,exteriors_sha256:sha(f),signed_mask_sha256:sha(mask)};
writeFileSync(output,JSON.stringify(packet)+'\n');
console.log(JSON.stringify({rounds:rounds.map(r=>[r.input,r.rejected.length,r.remaining]),signed_mask_sha256:packet.signed_mask_sha256}));
