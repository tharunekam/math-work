import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {prepareAmbientContext} from './screen.mjs';
import {signedPlaneFrontier} from '../aperiodic-signed-plane-frontier.mjs';
import {signedPhysicalProjection} from '../project-conditional-signed-sixflat-flags.mjs';
import {translatedFragmentScreen} from '../../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';

const [dir,mask,target,previous,budgetText,out]=process.argv.slice(2),t=Number(target),budget=Number(budgetText);
if(!out||!Number.isInteger(t)||!Number.isInteger(budget)||budget<1||budget>2048)throw Error('Expected STUDY_DIR MASK TOTAL PRIOR_PATH_OR_DASH BUDGET OUTPUT');
const read=name=>JSON.parse(readFileSync(join(dir,'ambient-no21',name))),hash=b=>createHash('sha256').update(b).digest('hex');
const {context,geometry:c}=prepareAmbientContext(dir,mask),roots=read('d41-1170-full-second-pencil.json'),physical=read('d41-1170-physical-refinement.json');
if(!physical.remaining_roots.includes(t))throw Error('Excluded or incorrect subroot');
const node=roots.children.find(q=>q.path[1][1]===t),prefix=[[41,1170],[1380,t]];
if(!node?.options?.length||JSON.stringify(node.path)!==JSON.stringify(prefix))throw Error('Original signed frontier differs');
const h=signedPhysicalProjection({graph:{A:c.A},original:c.initial},{F:Uint8Array.from(c.physical),fr:c.fragments},prefix);
if(h.conflicts.length||h.rows[2].includes(21))throw Error('Reference necessary conditions already eliminated the root');
const rec=physical.preprojection_phenomena.find(q=>q.t===t);
if(rec.new_positive!==h.newPositive.length||rec.new_exterior!==h.newNegative.length||JSON.stringify(rec.mandatory)!==JSON.stringify(h.rows[2]))throw Error('Conditional physical scan differs');
context.allowed=Uint8Array.from(h.flags.subarray(4374,6561),x=>x===2?0:1);context.allowed[21]=0;
context.glue=translatedFragmentScreen(c.fragments.map((r,k)=>[r[0],h.rows[k],r[2]]),h.flags);
const rootspec={signs:[],points:h.rows[2]},start=node.options.slice().reverse().map(value=>[...prefix,[node.axis,value]]);
let pending=start,previousHash=null,wave=1;
if(previous!=='-'){
 const raw=readFileSync(previous),prior=JSON.parse(raw);
 if(JSON.stringify(prior.root)!==JSON.stringify(prefix)||!prior.pending.length||prior.nodes.some(q=>q.end==='complete-internal-pair-table'||q.end?.[0]==='complete-internal-pair-table'))throw Error('Wrong or terminal predecessor');
 pending=prior.pending;previousHash=hash(raw);wave=prior.wave+1;
}else if(t===1267){throw Error('The 1267 subtree has an existing 1024-node pilot, which must be resumed');}
if(pending.some(path=>path.length<3||JSON.stringify(path.slice(0,2))!==JSON.stringify(prefix)))throw Error('Nonlocal pending path');
const next=signedPlaneFrontier(context,rootspec,pending,budget);
writeFileSync(out,JSON.stringify({condition:'21 outside canonical P1',absolute_signed_cells:638103,conditional_physical:true,root:prefix,wave,previous_sha256:previousHash,...next})+'\n');
console.log(JSON.stringify({t,wave,nodes:next.nodes.length,remaining:next.pending.length,internal_tables:next.nodes.filter(q=>q.end==='complete-internal-pair-table'||q.end?.[0]==='complete-internal-pair-table').length}));
