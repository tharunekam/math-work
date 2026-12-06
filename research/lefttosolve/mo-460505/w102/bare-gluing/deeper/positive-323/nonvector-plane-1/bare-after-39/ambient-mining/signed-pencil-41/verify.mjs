import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {prepare} from '../../screen-bare-p1.mjs';

const here=dirname(fileURLToPath(import.meta.url));
const read=f=>JSON.parse(readFileSync(join(here,f)));
const requireValue=(v,m)=>{if(!v)throw Error(m);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const N=2187,C=prepare(),F=C.physical,mask=readFileSync(process.argv[2]);
const p=read('first-pencil-marker-certificates.json'),q=read('conditional-pair-251-certificates.json');
const sha=x=>createHash('sha256').update(x).digest('hex');
requireValue(sha(F)===q.base_physical_sha256&&sha(mask)===q.signed_input_sha256&&sha(mask)===p.frozen_mask_sha256,'frozen inputs changed');
function add(x,y){
 let a=x,b=y,z=0,place=1;
 for(let i=0;i<7;i++){z+=((a%3+b%3)%3)*place;a=Math.floor(a/3);b=Math.floor(b/3);place*=3;}
 return z;
}
const neg=x=>add(x,x),sub=(x,y)=>add(x,neg(y)),rep=x=>Math.min(x,neg(x)),axis=(x,y)=>rep(sub(x,y));
function assign(input,d,t){
 const D=new Map(input);
 for(const e of new Set([d,rep(add(d,t)),rep(sub(d,t))])){
  requireValue(!D.has(e)||D.get(e)===t,'incompatible signed premise');D.set(e,t);
 }
 return D;
}
function options(D,d){
 const out=[];
 for(let t=0;t<N;t++){
  if(rep(t)===d||t!==0&&D.get(rep(t))===0)continue;
  const arms=new Set([d,rep(add(d,t)),rep(sub(d,t))]);
  if([...arms].some(e=>D.has(e)&&D.get(e)!==t||((mask[(e*N+t)>>3]>>((e*N+t)&7))&1)))continue;
  out.push(t);
 }
 return out;
}
function verifyStep(x,y,z,D){
 requireValue(x!==y&&D.has(axis(x,y))&&sub(D.get(axis(x,y)),add(x,y))===z,'invalid ternary line');
}
function joinPoints(start,D,steps,annotated=false){
 const points=new Set(start);
 requireValue(points.size===start.length,'repeated initial point');
 for(const op of steps){
  const [x,y,z,d,t]=op;
  requireValue(points.has(x)&&points.has(y)&&!points.has(z),'unavailable endpoints or repeated conclusion');
  verifyStep(x,y,z,D);
  if(annotated)requireValue(axis(x,y)===d&&D.get(d)===t,'false signed annotation');
  points.add(z);
 }
 return points;
}
function closure(seed,D){
 const present=new Set(seed);
 let changed=true;
 while(changed&&present.size<28){
  changed=false;const xs=[...present].sort((a,b)=>b-a);
  for(let i=0;i<xs.length&&present.size<28;i++)for(let j=i+1;j<xs.length&&present.size<28;j++){
   const x=xs[i],y=xs[j],d=axis(x,y);
   if(!D.has(d))continue;
   const z=sub(D.get(d),add(x,y));if(!present.has(z)){present.add(z);changed=true;}
  }
 }
 return present;
}
requireValue(eq(p.seed,C.fragments[2][1])&&eq(options(C.initial,41),p.domains)&&p.domains.length===673,'first pencil mismatch');
const witnesses=new Map(p.traces.map(r=>[r.t,r]));
requireValue(witnesses.size===p.traces.length&&new Set(p.unresolved).size===p.unresolved.length,'repeated first-pencil case');
const tally={};let markerJoins=0;
for(const t of p.domains){
 const D=assign(C.initial,41,t),baseline=closure(p.seed,D),marked=closure([...p.seed,21],D);
 const tag=baseline.size>=28?'primary-impossible':baseline.has(21)?'requires-21':marked.size>=28?'excludes-21':'undetermined';
 tally[tag]=(tally[tag]??0)+1;
 if(tag==='undetermined'){requireValue(p.unresolved.includes(t)&&!witnesses.has(t),'mistaken open class');continue;}
 const r=witnesses.get(t);requireValue(r?.label===tag,'wrong sign of marker implication');
 const S=joinPoints(tag==='excludes-21'?[...p.seed,21]:p.seed,D,r.steps,true);
 requireValue(tag==='requires-21'?S.has(21):S.size>=28,'marker certificate insufficient');markerJoins+=r.steps.length;
}
requireValue(tally['excludes-21']===325&&tally['requires-21']===2&&tally.undetermined===346&&witnesses.size===327,'incomplete marker tally');
const D0=assign(C.initial,...q.primary),known=new Map(),exterior=new Map();
for(const rec of q.conditional_positives){
 requireValue(!known.has(rec.k),'duplicate plane seed');const base=[];
 for(let x=0;x<N;x++)if(F[rec.k*N+x]===1)base.push(x);
 requireValue(eq(base,rec.base),'positive seed not in the initial physical ledger');
 const pts=joinPoints(base,D0,rec.joins);
 requireValue(eq([...pts],rec.points),'conditional positive derivation changed');known.set(rec.k,pts);
}
for(const r of q.conditional_exteriors){
 const key=r.k*N+r.x;requireValue(!exterior.has(key),'duplicated exterior certificate');let v=r.x;
 for(const [fixed,x,y] of r.steps){requireValue(v===x&&known.get(r.k)?.has(fixed),'invalid exterior transfer');verifyStep(fixed,x,y,D0);v=y;}
 requireValue(v===r.base_exterior&&F[r.k*N+v]===2,'transfer does not end at a known exterior');exterior.set(key,true);
}
const candidates=options(D0,q.axis),reject=new Set();let secondaryJoins=0;
requireValue(eq(candidates,q.legal_candidates)&&candidates.length===304,'second pencil input mismatch');
for(const r of q.witnesses){
 requireValue(candidates.includes(r.t)&&!reject.has(r.t),'duplicate or irrelevant negative');reject.add(r.t);
 const pts=joinPoints([...known.get(r.plane)],assign(D0,q.axis,r.t),r.steps);
 if(r.end[0]==='capacity')requireValue(pts.size>=28,'missing 28-point witness');
 else requireValue(r.end[0]==='exterior'&&pts.has(r.end[1])&&exterior.has(r.plane*N+r.end[1]),'unproven exterior');
 secondaryJoins+=r.steps.length;
}
const remainder=candidates.filter(t=>!reject.has(t));
requireValue(reject.size===251&&eq(remainder,q.retained_by_direct_physical_test),'second pencil is not partitioned');
const old=read('../../ambient-no21/d41-1170-physical-refinement.json');
requireValue(eq(old.remaining_roots,q.remaining_after_no21_pencil)&&old.remaining_roots.length===40&&old.remaining_roots.every(t=>remainder.includes(t)),'conditional frontiers disagree');
console.log(JSON.stringify({first_census:tally,first_witness_joins:markerJoins,physical_pair_witnesses:reject.size,physical_secondary_joins:secondaryJoins,physical_only_remainder:remainder.length,prior_exterior_pencil_remainder:old.remaining_roots.length}));
