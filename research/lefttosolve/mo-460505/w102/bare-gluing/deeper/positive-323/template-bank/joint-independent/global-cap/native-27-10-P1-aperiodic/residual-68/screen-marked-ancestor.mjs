// Reproduce exactly one registered secondary in a fresh or interrupted output directory.
import {readFileSync,writeFileSync,renameSync,mkdirSync,existsSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {sampleNativeData} from '../../native-1553-marked-physical/verify-coordinate-28-point.mjs';
import {rebuildScopedNativeTables} from '../../rebuild-scoped-native-tables.mjs';
import {independentSignedGeometry} from '../../positive-native-packing/1812-forward/verify-native-capacity-steps.mjs';
import {propagateKnownExteriors} from '../verify-and-project.mjs';
import {restrictToChosenNativeHosts,surveyMarkedPeriodConsequences} from '../secondary-four/marked-pair-domains.mjs';
import {saturateNonvectorFragments,physicallySupportedOrbits} from '../secondary-four/saturate-nonvector-fragments.mjs';
import {projectCompleteNativeAncestor} from './project-complete-native-ancestor.mjs';
import {screenMarkedSecondary} from './marked-ancestor.mjs';
if(typeof Uint8Array.fromBase64!=='function')Object.defineProperty(Uint8Array,'fromBase64',{value:s=>new Uint8Array(Buffer.from(s,'base64'))});
const here=dirname(fileURLToPath(import.meta.url)),parent=resolve(here,'..'),cap=resolve(here,'../..');
const read=p=>JSON.parse(readFileSync(p,'utf8')),inflate=s=>new Uint8Array(inflateSync(Buffer.from(s,'base64'))),sha=b=>createHash('sha256').update(b).digest('hex');
const rosterPin='cc43099a02809cfbcfa97ad3284e7c36ad92b00c',sourcePin='0f956ac2eb09b6a771f8f177506904f059480d6c';
function assert(b,msg){if(!b)throw Error(msg);}
function main(id,output){
 const roster=read(join(here,'roster.json'));
 assert(roster.new_complete_marked_membership_screen_order.includes(id),'secondary outside this 66-case scoped workload');
 mkdirSync(output,{recursive:true});const file=join(output,'secondary-'+id+'.json');
 if(existsSync(file)){const prior=read(file);assert(prior.roster===rosterPin&&prior.source===sourcePin&&JSON.stringify(prior.scope)===JSON.stringify([[27,10],[19,id]])&&typeof prior.kind==='string','mismatched prior output');console.log('Previously computed '+file);return;}
 const C=read(join(cap,'native-short-equivalences-and-1996.json')).coordinate_catalogue;
 const plane0=read(join(cap,'native-1553-marked-physical/complete-third-partition.json')).original_plane;
 const root=read(join(cap,'native-27-10-signed-24302-root-domain.json')),M=inflate(root.positive_mask_zlib_base64);
 const abs=inflate(read(join(cap,'absolute-signed-635483-native-rechecked.json')).bitmask_zlib_base64),horn=inflate(read(join(cap,'native-27-10-single-line-horn-16-axis-audit.json')).new_conditional_signed_mask_zlib_base64);
 for(let i=0;i<M.length;i++)M[i]&=~(abs[i]|horn[i]);
 const physical=read(join(parent,'physical-propagation.json')),base=new Uint8Array(3481*2187);
 for(const i of[0,1000,2000,3000])base.set(inflate(read(join(cap,'native-27-10-physical-931/shard-'+i+'.json')).zlib_base64),i*2187);
 assert(sha(base)===physical.input_status_sha256,'initial physical flags hash');
 for(const stage of physical.stages)for(const[f,x]of stage.steps){assert(!base[2187*f+x],'repeated physical update');base[2187*f+x]=2;}
 assert(sha(base)===physical.final_status_sha256,'updated physical hash');
 const projected=read(join(parent,'full-signed-native-projection.json')),clear=(d,t)=>{const k=2187*d+t;M[k>>3]&=~(1<<(k&7));};
 for(const st of projected.stages)for(const w of st.witnesses)for(const d of w[6])clear(d,w[4]);assert(sha(M)===projected.positive_signed_sha256,'signed projection hash');
 const final=read(join(parent,'after-1462-and-1414.json'));for(const st of final.stages)for(const r of st.wholly_new_signed_orbits)for(const d of r.axes)clear(d,r.t);
 assert(sha(M)===roster.root_signed_sha256&&sha(M)===final.final_positive_sha256,'reserved signed input hash');
 const g=sampleNativeData(C,[[27,10],[19,id]]),allowed=(d,t)=>!!(M[(2187*d+t)>>3]&(1<<((2187*d+t)&7))),wanted=new Set(roster.remaining_68);
 const R=rebuildScopedNativeTables(g,C,root.kept_native).map(rr=>rr.filter(h=>(h.support!==19||wanted.has(h.id))&&!(h.support===1&&h.id===1812)&&h.cells.every(([d,t])=>allowed(d,t))));
 assert(R[19].length===68&&R.reduce((n,r)=>n+r.length,0)===24158,'reserved native row counts');
 const api={restrict:restrictToChosenNativeHosts,survey:surveyMarkedPeriodConsequences,propagate:propagateKnownExteriors,complete:projectCompleteNativeAncestor,saturate:saturateNonvectorFragments,project:physicallySupportedOrbits,geometry:independentSignedGeometry,hash:sha};
 const v=screenMarkedSecondary(g,base,M,R,plane0,api);v.roster=rosterPin;v.source=sourcePin;v.scope=[[27,10],[19,id]];
 const temp=file+'.'+process.pid+'.tmp';writeFileSync(temp,JSON.stringify(v)+'\n',{flag:'wx'});renameSync(temp,file);
 console.log(JSON.stringify({id,kind:v.kind,narrowest:v.narrowest?.[0],signed_sha256:v.positive_sha256}));
}
if(process.argv.length!==4)throw Error('usage: node screen-marked-ancestor.mjs original_secondary_id output_directory');
main(Number(process.argv[2]),resolve(process.argv[3]));
