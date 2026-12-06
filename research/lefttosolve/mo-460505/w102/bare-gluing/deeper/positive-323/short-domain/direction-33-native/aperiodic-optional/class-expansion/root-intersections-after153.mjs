import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {inputs} from '../search-optional.mjs';
import {primaryPhysical,extendPhysical} from './verify-primary-physical-third.mjs';
import {local153} from './signed-native-after-153.mjs';
import {directPhysical,auditDirect,localLineFlags} from './verify-local-fourth.mjs';
import {solveMarkedIntersection} from '../../fragment-intersection/search-fragment-intersections.mjs';
import {verifyMarkedLeaf} from '../../fragment-intersection/verify-fragment-contradiction.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const sha=b=>createHash('sha256').update(b).digest('hex');

export function projectedPhysical(g,flags,prior){
 const {N,F,rep,add,sub}=g,mask=prior.slice(),positives=[];
 for(let f=0;f<F;f++){
  const p=[],outside=[];for(let x=0;x<N;x++){const z=flags[f*N+x];if(z===1)p.push(x);else if(z===2)outside.push(x);}
  positives.push(p);
  for(let j=1;j<p.length;j++)for(let i=0;i<j;i++){
   const d=rep[sub(p[i],p[j])],s=add(p[i],p[j]);
   for(const v of outside){const t=add(v,s),n=N*d+t;if(mask[n>>3]&(1<<(n&7)))continue;
    for(const a of[d,rep[add(d,t)],rep[sub(d,t)]]){const m=N*a+t;mask[m>>3]|=1<<(m&7);}
   }
  }
 }
 return {positives,mask};
}

export function rootIntersection(g,base,prior,hosts,ops) {
 const local=ops.extend(g,base,hosts,ops);if(!local.flags)return {status:'excluded_join',physical:local.certificate};
 const {mask,positives}=projectedPhysical(g,local.flags,prior);
 const env={G:g,bare:local.flags,positives,primary:hosts[0],secondary:hosts[1],baseDefects:g.D,p1Outside:new Set(),negative:mask};
 const result=ops.solve(env,0,0,{roundLimit:100});
 const outcome={status:result.status==='excluded'?'excluded':'bounded',physical:local.certificate,conditional_signed_sha256:ops.digest(mask),result};
 if(result.status==='excluded')outcome.checked=ops.verify(env,result);
 return outcome;
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const r=read(process.argv[2]),k=r.primary,i=r.original_case,E=inputs(k),g={...E.G,F:3481,D:E.baseDefects};
 const own=read('./remaining-after-153.json').primary_models.find(m=>m.primary===k).unclassified.find(s=>s[0]===i);
 assert.ok(own&&['local','local_after_64_census'].includes(own[2]));
 const h=read('../../primary-'+k+'-native-35.json').cases[i];assert.deepEqual(h.unconditioned_row,r.native);
 const ops={extend:extendPhysical,direct:directPhysical,audit:auditDirect,local:localLineFlags,digest:sha,solve:solveMarkedIntersection,verify:verifyMarkedLeaf};
 const prior=local153(k,g),result=rootIntersection(g,primaryPhysical(k),prior.mask,[E.primary,h.cells],ops);assert.deepEqual(result,r.result);
 console.log(JSON.stringify({k,i,status:result.status,terminal:result.checked?.terminal}));
}
