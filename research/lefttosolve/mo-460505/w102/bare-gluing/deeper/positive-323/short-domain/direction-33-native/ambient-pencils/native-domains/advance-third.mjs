import {readFileSync,writeFileSync,mkdirSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {childInputs,childState} from './verify-native-domains.mjs';
import {optionalCommon,verifyPhysicalStatusPath,verifyThird} from './1660-030-third/verify-six.mjs';
import {extractPencilStatus} from './extract-extra-status.mjs';
import {project} from '../../project-all-fragments.mjs';
import {reverseProject} from '../reverse-all-fragments.mjs';
import {solveMarkedIntersection} from '../../fragment-intersection/search-fragment-intersections.mjs';
import {verifyMarkedLeaf} from '../../fragment-intersection/verify-fragment-contradiction.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';

export function searchThird(env,outer,root,mandatory,id,mask,helpers) {
 const {E,g,hash}=env,{state:parent,second}=outer,third=env.bank.find(r=>r.support===mandatory.examined_support&&r.id===id)?.cells;
 if(!third||!mandatory.passed.includes(id))throw Error('Unexpected descendant signed ID');
 const {project,reverse,extract,cap,checkCap,solve,checkLeaf,checkPath}=helpers,hosts=[E.primary,second,third],waves=[];
 let state=parent,terminal=null,deep=null;
 for(let j=0;j<3;j++){
  const next=project(g,{...state,hosts,extra:[]});
  if(next.failure){
   const args={...g,native:g.D,flags:state.flags,primary:E.primary,secondary:second,additionalHosts:[third],extra:[]};
   if(next.failure==='capacity'){const proof=cap(args);if(proof.reason!=='capacity')throw Error('Pencil capacity missing');terminal={reason:'capacity',proof,physical:checkCap({...args,witness:proof})};}
   else if(next.failure==='status'){const args={...state,first:E.primary,second,extra:[],additionalHosts:[third],only:null},proof=extract(g,args);terminal={reason:'status',proof,physical:checkPath(g,{...args,proof})};}
   else throw Error('Unrecognized projection conflict');
   break;
  }
  const mark={flags:hash(next.flags),classes:hash(new Uint8Array(next.K.buffer))};
  const stable=waves.at(-1)?.flags===mark.flags&&waves.at(-1)?.classes===mark.classes;
  waves.push(mark);state=next;if(stable)break;
 }
 if(!terminal){
  const positive=Array.from({length:g.F},()=>[]);for(let i=0;i<state.flags.length;i++)if(state.flags[i]===1)positive[(i/g.N)|0].push(i%g.N);
  const D=E.baseDefects.slice();for(const [d,t]of third)D[d]=D[g.opp[d]]=t;
  const local={...E,baseDefects:D,bare:state.flags,positives:positive,secondary:second,negative:Uint8Array.from(E.negative,(v,i)=>v|mask[i])};
  const proof=solve(local,root.k,root.i);if(proof.status==='excluded')terminal={reason:'translated',proof,physical:checkLeaf(local,proof)};
  else deep={points:proof.marked_size,additional:proof.additional,derived:proof.derived_memberships};
 }
 let control=parent;for(const want of waves){control=reverse(g,{...control,hosts,extra:[]});
  if(control.failure||hash(control.flags)!==want.flags||hash(new Uint8Array(control.K.buffer))!==want.classes)throw Error('Reversed physical wave differs');}
 if(terminal?.reason==='status'){const v=checkPath(g,{...control,first:E.primary,second,additionalHosts:[third],extra:[],proof:terminal.proof});
  if(JSON.stringify(v)!==JSON.stringify(terminal.physical))throw Error('Physical status check differs');}
 return {sample:323,condition:[1297,33],primary:root.k,native35_index:root.i,third_support:mandatory.examined_support,third_id:id,third_table:third,second_table:second,parent_waves:mandatory.old_waves,waves,terminal,status:terminal?'excluded':'bounded',deep,common_signed_sha256:hash(mask)};
}

export function cumulative(g){
 const hash=x=>createHash('sha256').update(x).digest('hex'),mask=optionalCommon(),p=JSON.parse(readFileSync(new URL('../../aperiodic-optional/native-propagation/signed-domain.json',import.meta.url)));
 for(const [d,t] of p.fresh)for(const a of [d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){const i=g.N*a+t;mask[i>>3]|=1<<(i&7);}
 assert.equal(hash(mask),p.sha256);
 const last=JSON.parse(readFileSync(new URL('./1660-030-third/complete-root.json',import.meta.url)));for(const [d,t]of last.new_families_under_D33)for(const a of [d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){const i=g.N*a+t;mask[i>>3]|=1<<(i&7);}
 assert.equal(hash(mask),last.joint_signed_sha256);return mask;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [directory,j,rootFile,output,...asked]=process.argv.slice(2),k=Number(j),root=JSON.parse(readFileSync(rootFile));
 assert.equal(root.k,k);const env=childInputs(directory,k),outer=childState(env,root),mask=cumulative(env.g);
 env.hash=b=>createHash('sha256').update(b).digest('hex');mkdirSync(output,{recursive:true});
 const helpers={project,reverse:reverseProject,extract:extractPencilStatus,cap:testTwoHosts,checkCap:verifyTwoHostPencil,solve:solveMarkedIntersection,checkLeaf:verifyMarkedLeaf,checkPath:verifyPhysicalStatusPath};
 for(const id of (asked.length?asked.map(Number):root.passed)){
  const name=join(output,'row-'+id+'.json');let r;
  if(existsSync(name)){r=JSON.parse(readFileSync(name));assert.equal(r.common_signed_sha256,env.hash(mask));}
  else{r=searchThird(env,outer,root,root,id,mask,helpers);writeFileSync(name,JSON.stringify(r)+'\n',{flag:'wx'});}
  assert.equal(r.primary,k);assert.equal(r.native35_index,root.i);assert.deepEqual(r.parent_waves,root.old_waves);
  console.log(JSON.stringify({support:root.examined_support,id,...verifyThird(env,outer,r,mask)}));
 }
}
