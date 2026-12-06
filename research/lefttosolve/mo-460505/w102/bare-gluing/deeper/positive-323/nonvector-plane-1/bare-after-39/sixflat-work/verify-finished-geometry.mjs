import {readFileSync, writeFileSync, existsSync} from 'node:fs';
import {resolve, join} from 'node:path';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {readSixFlatContext, rootSixAssignments} from '../project-all-marked-sixflat-signed-axes.mjs';
import {signedSixFlatNode} from '../solve-marked-sixflat-signed-planes.mjs';
import {applySixMask} from '../resume-conditioned-sixflat-search.mjs';
import {signedPhysicalProjection} from '../project-conditional-signed-sixflat-flags.mjs';
import {prepare} from '../screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {loadInputs, replay} from '../ambient-mining/signed-gluing/verify.mjs';

const dir=resolve(process.argv[2]),lane=Number(process.argv[3]),lanes=Number(process.argv[4]),out=process.argv[5];
if(!out||!Number.isInteger(lane)||!Number.isInteger(lanes)||lanes<1||lane<0||lane>=lanes)throw Error('Expected STUDY_DIR LANE LANE_COUNT OUTPUT');
const bytes=p=>readFileSync(join(dir,p)), read=p=>JSON.parse(bytes(p));
const hash=b=>createHash('sha256').update(b).digest('hex');
const identical=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const req=(v,msg)=>{if(!v)throw Error(msg);};
const originalFrontier=read('sixflat-314-first-combined-signed-frontier.json');
const first=read('sixflat-first-signed-level.json'),bounds=read('sixflat-all-root-signed-projection.json');
const rootStates=new Map(originalFrontier.root_states.map(r=>[r.t,r]));
const ctx0=readSixFlatContext(dir),physical=prepare(),src={F:Uint8Array.from(physical.physical),fr:physical.fragments};
const sourceMask=read('ambient-mining/absolute-signed-636101.json');
const mask101=inflateSync(Buffer.from(sourceMask.bitmask_zlib_base64,'base64'));
req(hash(mask101)===sourceMask.bitmask_sha256,'original ambient bitmap');
const verified=loadInputs(),mask174=Buffer.from(verified.negative);
const six=replay(read('ambient-mining/signed-gluing/checkpoints/0-100.json'),verified).filter(r=>r.terminal);
req(six.length===6,'six geometric proofs');let more=0;
for(const row of six){
 const d=Math.floor(row.code/2187),t=row.code%2187,A=verified.A;
 for(const e of new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])){
   const k=e*2187+t,bit=1<<(k&7);if(!(mask174[k>>3]&bit)){mask174[k>>3]|=bit;more++;}
 }
}
req(more===18,'six complete families');
const manifest=read('ambient-mining/signed-closure-clause-manifest.json'),extended=[];
for(const b of manifest.blocks){
 const raw=bytes('ambient-mining/'+b.path);req(hash(raw)===b.sha256,'clause checksum');
 for(const v of JSON.parse(raw).rows)extended.push({cells:v.cells});
}
req(extended.length===8453,'clause completeness');
const A=ctx0.graph.A;
const signedRoot=rootSixAssignments(ctx0).find(r=>r.d===314);
req(signedRoot&&identical(signedRoot.options.map(r=>r.t),first.root.options)&&first.root.options.length===80,'first axis census');
req(first.children.length===80&&identical(first.children.map(r=>r.total),first.root.options),'first child census');
const stats={nodes:0,branch:0,empty:0,ambient:0,verified_pair_joins:0,verified_small_closed_pairs:0,ends:{},by_root:[]};

// Physical check of the exact leaf witness under the actual signed map reconstructed by
// the geometry evaluator at this node. No search for alternate obstruction seeds is used.
function certifiedProbe(witness) {
 return (_coordinateTable,signed)=>{
   if(!witness)return {witnesses:[]};
   const D=new Map(signed),P=witness.seed.slice(),S=new Set(P);
   req(P.length===3&&S.size===3,'bad triangle');
   for(const [x,y,d,t,z] of witness.joins){
     req(x!==y&&S.has(x)&&S.has(y)&&!S.has(z)&&A.axis(x,y)===d&&D.get(d)===t&&A.minus(t,A.plus(x,y))===z,'bad signed pair');
     S.add(z);P.push(z);stats.verified_pair_joins++;
   }
   req(witness.points.length===S.size&&new Set(witness.points).size===S.size&&witness.points.every(x=>S.has(x)),'claimed closed points');
   if(S.size<28){
     req(S.size>3&&S.size<27,'wrong small closed size');
     for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){
       const x=P[i],y=P[j],t=D.get(A.axis(x,y));
       req(t!==undefined&&S.has(A.minus(t,A.plus(x,y))),'proper subset not closed');stats.verified_small_closed_pairs++;
     }
   }
   stats.ambient++;return {witnesses:[witness]};
 };
}
function matchNode(ctx,path,claimed){
 const reason=claimed.end?.[0];
 req(reason!=='complete-internal-table','complete internal model found: '+JSON.stringify(claimed));
 const actual=signedSixFlatNode({...ctx,probe:certifiedProbe(reason==='ambient-overflow'?claimed.end[1]:null)},path);
 for(const key of ['end','axis','options','size','available']) {
   if(key==='end'&&claimed.end?.[0]==='translated-fragment'&&actual.end?.[0]==='translated-fragment') {
     const normalize=e=>[...e.slice(0,3),e[3].slice().sort((a,b)=>a-b),...e.slice(4)];
     req(identical(normalize(claimed.end),normalize(actual.end)),'translated fragment geometry differs at '+JSON.stringify(path));
     continue;
   }
   req(identical(claimed[key],actual[key]),'geometric mismatch '+key+' at '+JSON.stringify(path)+': expected '+JSON.stringify(claimed[key])+' computed '+JSON.stringify(actual[key]));
 }
 if(claimed.end){stats.ends[reason]=(stats.ends[reason]??0)+1;}
 else if(claimed.options.length)stats.branch++;else stats.empty++;
 stats.nodes++;
}
function context(stage,total){
 const c={...ctx0,absolute:Buffer.from(stage==='global174'?mask174:stage==='global101'?mask101:ctx0.absolute),
   clauses:stage.startsWith('global')?[...ctx0.clauses,...extended]:ctx0.clauses};
 if(stage!=='base')applySixMask(c,bounds.excluded_canonical_orbits);
 if(stage==='physical'||stage.startsWith('global')){
   const h=signedPhysicalProjection(c,src,[[314,total]]);c.conflicts=h.conflicts;
   c.localPhysical=h.flags.subarray(4374,6561);
   c.glue=translatedFragmentScreen(physical.fragments.map((v,k)=>[v[0],h.rows[k],v[2]]),h.flags);
 }
 return c;
}
matchNode(ctx0,[],first.root);
for(let index=lane;index<80;index+=lanes){
 const child=first.children[index],t=child.total,initialCount=stats.nodes;
 matchNode(ctx0,[[314,t]],child);
 if(!child.options?.length){req(!rootStates.has(t),'unexpected fresh root');stats.by_root.push({t,nodes:1,packets:0});continue;}
 const state=rootStates.get(t);req(state,'missing frozen root');
 let pending=child.options.slice().reverse().map(k=>[[314,t],[child.axis,k]]),priorHash=null,wave=0;
 const contexts=new Map([['base',ctx0]]),packets=[];
 while(pending.length){
   wave++;req(wave<=100,'unbounded saved chain');
   const path=wave<=state.wave?(wave===state.wave?state.path:'sixflat-314-'+t+'-wave-'+wave+'.json'):
      'sixflat-work/checkpoints/'+t+'/'+priorHash+'.json';
   req(existsSync(join(dir,path)),'unpublished necessary successor '+path);
   const raw=bytes(path),q=JSON.parse(raw);
   req(q.case==='bare-P1-in-marked-six-flat'&&q.root_total===t&&q.wave===wave&&identical(q.initial_pending,pending),'frontier identity '+path);
   if(wave>state.wave)req(q.previous_sha256===priorHash,'predecessor SHA '+path);
   const stage=q.unconditional_signed_cells===636174?'global174':q.unconditional_signed_cells===636101?'global101':q.physical_root?'physical':q.mask?'mask':'base';
   if(!contexts.has(stage))contexts.set(stage,context(stage,t));
   const c=contexts.get(stage);
   const work=pending.slice();
   for(const node of q.nodes){
     if(node.end?.[0]==='conditional-physical-contradiction'){
       req(q.nodes.length===1&&identical(node.path,[[314,t]])&&c.conflicts?.length&&identical(node.end[1],c.conflicts),'invalid whole-root physical conflict');
       work.length=0;stats.nodes++;continue;
     }
     const tail=work.pop();req(tail&&identical(tail,node.path),'invalid DFS coverage '+path);
     matchNode(c,node.path,node);
     if(node.options){
       req(new Set(node.options).size===node.options.length,'duplicate child');
       for(let i=node.options.length-1;i>=0;i--)work.push([...node.path,[node.axis,node.options[i]]]);
     }
   }
   req(q.nodes.length>0&&identical(work,q.pending),'pending predecessor disagreement '+path);
   pending=work;priorHash=hash(raw);
   if(wave===state.wave)req(priorHash===state.src_sha256&&pending.length===state.pending,'recorded earlier frontier');
   packets.push({path,sha256:priorHash,nodes:q.nodes.length});
 }
 stats.by_root.push({t,nodes:stats.nodes-initialCount,packets});
 console.log('verified D314='+t+' '+(stats.nodes-initialCount)+' decision nodes');
}
writeFileSync(out,JSON.stringify({specimen:323,condition:'P1 in its six-dimensional anchor span',lane,lanes,root_options:80,...stats})+'\n');
console.log(JSON.stringify({lane,lanes,roots:stats.by_root.length,nodes:stats.nodes,ambient:stats.ambient,joins:stats.verified_pair_joins,small_closed_pairs:stats.verified_small_closed_pairs}));
