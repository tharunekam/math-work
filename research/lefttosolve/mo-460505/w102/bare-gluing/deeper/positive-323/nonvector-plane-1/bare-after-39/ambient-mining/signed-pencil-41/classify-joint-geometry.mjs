import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {preparePairModels,replayNativeRow} from './joint-carriers.mjs';
import {signedPhysicalProjection} from '../../project-conditional-signed-sixflat-flags.mjs';
import {translatedFragmentScreen} from '../../../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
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
export function classifyNativePairs(g,n,pairs,projection=signedPhysicalProjection,glueMaker=translatedFragmentScreen){
 const {A,N,projected,context,geometry}=g,D0=new Map(g.initial);
 for(const e of [41,1141,1211])D0.set(e,1170);
 const h=projection({graph:{A},original:D0},{F:Uint8Array.from(projected.flags),fr:geometry.fragments.map((r,k)=>[r[0],projected.rows[k],r[2]])},n.cells);
 const D=new Map(D0);for(const [d,t]of n.cells)D.set(d,t);
 if(h.conflicts.length)return {root_failure:h.conflicts,additional_positives:h.newPositive.length,additional_exteriors:h.newNegative.length,physical_rejections:[],marked_rejections:[],remaining:[]};
 const physical=evaluateNewModel({ctx:context},h,D,pairs).filter(x=>x.end),blocked=new Set(physical.map(q=>q.id.join('/'))),marked=[],left=[];
 const glue=glueMaker(geometry.fragments.map((r,k)=>[r[0],h.rows[k],r[2]]),h.flags),flags=h.flags.subarray(2*N,3*N);
 for(const row of pairs){
  if(blocked.has(row.id.join('/')))continue;const signed=new Map(D);
  for(const [d,t]of row.cells){if(signed.has(d)&&signed.get(d)!==t)throw Error('inconsistent coupled signed table');signed.set(d,t);}
  const q=context.propagate(null,h.rows[2],flags,g.abs,signed,glue,A,()=>false);
  if(q.terminal){marked.push({id:row.id,end:q.terminal,points:q.points,steps:q.steps.filter(r=>r[1][0]!=='base'),signs:q.signSteps});continue;}
  left.push(row.id);
 }
 return {root_failure:null,additional_positives:h.newPositive.length,additional_exteriors:h.newNegative.length,physical_rejections:physical,marked_rejections:marked,remaining:left};
}
const [study,original,primary,templates,id,out]=process.argv.slice(2);
if(!out)throw Error('Expected study original_mask conditional_mask templates native_id output');
const g=preparePairModels(study,original,primary,templates),{native,kept}=replayNativeRow(g,Number(id)),result=classifyNativePairs(g,native,kept);
const pack={specimen:323,D41:1170,D1380:native.t,native_id:native.id,accepted_joint_input:kept.length,...result};
writeFileSync(out,JSON.stringify(pack)+'\n');
console.log(JSON.stringify({id:native.id,D1380:native.t,input:kept.length,root_failure:pack.root_failure?.length??0,physical:pack.physical_rejections.length,marked:pack.marked_rejections.length,remaining:pack.remaining.length,sha256:createHash('sha256').update(readFileSync(out)).digest('hex')}));
