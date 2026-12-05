import {createHash} from 'node:crypto';
import {join} from 'node:path';
import {json} from './verify-native-35.mjs';
import {activePencils,verifyContinuation} from './verify-continuation.mjs';
import {project} from '../double-projection/refined-native/two-native-waves.mjs';
import {testTwoHosts} from '../double-projection/refined-native/find-mandatory-pencils.mjs';
import {searchNativeChoices} from './search-joint-native.mjs';

const hash=v=>createHash('sha256').update(v).digest('hex');

export function searchRoot(input,k,index,limits) {
 const {g,first,mask,bank,here}=input;
 const root=json(join(here,'primary-'+k+'-native-35.json')).cases[index];
 if(!root||root.outcome!=='retained')throw Error('case outside prefiltered root catalogue');
 const second=root.cells,hosts=[first,second],focus=activePencils(g,hosts);
 const c={schema:'w102-general-native-first-v1',sample:323,conditional_on:[1297,33],primary_template:k,native_axis:35,native_sum:112,native_index:index,fixed_native_table:second,extra:[],focus,wave_hashes:[]};
 let state=input.state;
 function bounded(data){return {status:'bounded',sample:323,condition:[1297,33],primary_template:k,native_index:index,limits,physical_hashes:c.wave_hashes,...data};}
 function accept(){return {status:'excluded',sample:323,condition:[1297,33],primary_template:k,native_index:index,certificate:c,replay:verifyContinuation(input,c)};}
 for(let i=1;i<=2;i++){
   const next=project(g,{...state,hosts,extra:[],only:new Set(focus)});
   if(next.failure){
     if(next.failure==='status')return bounded({candidate_equality_conflict:{wave:i,class_id:next.class},reason:'positive physical equality path remains to be extracted'});
     if(next.failure!=='capacity')throw Error('unexpected projection state');
     const proof=testTwoHosts({...g,native:g.D,flags:state.flags,primary:first,secondary:second,additionalHosts:[],extra:[]});
     if(proof.reason!=='capacity')throw Error('forward capacity contradiction failed positive replay');
     c.direct={wave:i,kind:'capacity',proof,prior_flags:hash(state.flags),prior_classes:hash(new Uint8Array(state.K.buffer))};return accept();
   }
   state=next;c.wave_hashes.push(hash(state.flags));
 }
 const ordered=json(join(here,'primary-fixed-points.json')).models.find(row=>row.template===k).native_domain_sizes;
 const targets=ordered.filter(([d])=>!first.some(r=>r[0]===d)&&!second.some(r=>r[0]===d)).slice(0,limits.targets).map(row=>row.slice(0,2));
 const result=searchNativeChoices(g,{native:g.D,flags:state.flags,primary:first,secondary:second,negativeMask:mask,templateBank:bank,targets,maxIndividual:limits.maxIndividual,maxJoint:limits.maxJoint});
 if(result.status!=='excluded')return bounded({examined:result.examined,reason:'unresolved within the stated additional native domains or table limits'});
 c.constraints=result.constraints;c.joint_trials=result.joint_trials;
 return accept();
}
