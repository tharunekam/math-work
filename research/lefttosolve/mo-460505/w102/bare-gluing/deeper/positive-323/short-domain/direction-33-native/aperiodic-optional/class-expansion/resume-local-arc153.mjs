import assert from 'node:assert/strict';
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {inputs} from '../search-optional.mjs';
import {primaryPhysical,extendPhysical} from './verify-primary-physical-third.mjs';
import {local153} from './signed-native-after-153.mjs';
import {directPhysical,localLineFlags,auditDirect} from './verify-local-fourth.mjs';
import {filterNativeUniverse} from '../../filter-all-original-supports.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';
import {survivingMandatoryDomain} from './verify-next-domain.mjs';
import {prepareNativeGeometry,arcCensus} from './native-arc-consistency.mjs';
import {arcPhysicalRoot} from './verify-native-arc-root.mjs';
import {advanceArcChild} from './verify-native-arc-child.mjs';
import {solveMarkedIntersection} from '../../fragment-intersection/search-fragment-intersections.mjs';
import {verifyMarkedLeaf} from '../../fragment-intersection/verify-fragment-contradiction.mjs';

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const digest=b=>createHash('sha256').update(b).digest('hex');
const [v,ledger,boundText,...idsText]=process.argv.slice(2);
const k=Number(v),ids=idsText.map(Number),budget=Number(boundText);
if(![1660,1664].includes(k)||!/^remaining-after-\d+\.json$/.test(ledger)||!Number.isInteger(budget)||budget<1||budget>128||
   !ids.length||ids.some(i=>!Number.isInteger(i))||new Set(ids).size!==ids.length)
 throw Error('Usage: node resume-local-arc153.mjs 1660|1664 LATEST_OWNERSHIP.json MAX_NEW_CHILDREN(1-128) ORIGINAL_CASE_IDS...');
const ownership=read('./'+ledger),authorized=new Set(ownership.primary_models.find(m=>m.primary===k).unclassified.filter(z=>['local','local_after_64_census'].includes(z[2])).map(z=>z[0]));
if(ids.some(i=>!authorized.has(i)))throw Error('Closed or separately reserved original case');
const E=inputs(k),g={...E.G,F:3481,D:E.baseDefects},{bank,mask:bits}=local153(k,g),prepared=prepareNativeGeometry(g,bank);
const physical=primaryPhysical(k),rootCases=read('../../primary-'+k+'-native-35.json').cases;
const ops={extend:extendPhysical,direct:directPhysical,local:localLineFlags,audit:auditDirect,digest,arc:arcCensus,
  solve:solveMarkedIntersection,verify:verifyMarkedLeaf,gather:survivingMandatoryDomain,filter:filterNativeUniverse,capacity:testTwoHosts,verifyCapacity:verifyTwoHostPencil};
const directory=fileURLToPath(new URL('./after-153/',import.meta.url));mkdirSync(directory,{recursive:true});
function store(file,body) {if(existsSync(file)){assert.deepEqual(JSON.parse(readFileSync(file)),body);return;}
 writeFileSync(file,JSON.stringify(body)+'\n',{flag:'wx'});}
let newChildren=0;
for(const id of ids){
 const row=rootCases[id],tag=String(id).padStart(3,'0'),hosts=[E.primary,row.cells],root=arcPhysicalRoot(g,physical,hosts,bits,bank,prepared,ops);
 const outDir=join(directory,k+'-'+tag);mkdirSync(outDir,{recursive:true});
 const file=join(outDir,'root.json'),rootRec={specimen:323,condition:[1297,33],primary:k,original_case:id,native:row.unconditioned_row,source:'fe55241bd07601be1adf0f611eedbd6c4b5f5548',receipt:root.receipt};
 store(file,rootRec);
 if(root.receipt.status!=='bounded'){console.log(JSON.stringify({id,status:root.receipt.status}));continue;}
 const initial={flags:root.flags,negative:root.negative,hosts,universe:root.receipt.remaining_all_options.map(a=>new Set(a))};
 function visit(st,path,s,options){
  let open=false;
  for(const opt of options){
   const seq=[...path,[s,opt]],key=seq.map(r=>r.join('-')).join('_'),dest=join(outDir,key+'.json');
   if(existsSync(dest)){const prior=JSON.parse(readFileSync(dest));assert.deepEqual(prior.path,seq);assert.equal(prior.primary,k);assert.equal(prior.original_case,id);
    if(prior.leaf.status.startsWith('excluded_'))continue;}
   else if(newChildren>=budget){open=true;continue;}
   const chosen=bank.find(r=>r.support===s&&r.id===opt);assert.ok(chosen);
   const z=advanceArcChild(g,st,chosen,bank,prepared,ops),rec={specimen:323,condition:[1297,33],primary:k,original_case:id,source:'fe55241bd07601be1adf0f611eedbd6c4b5f5548',path:seq,leaf:z.receipt};
   const isNew=!existsSync(dest);store(dest,rec);if(isNew)newChildren++;
   if(z.receipt.status==='bounded'){
    if(seq.length>=5)open=true;else if(visit(z.state,seq,z.receipt.next_support,z.receipt.next))open=true;
   }
  }
  return open;
 }
 const unresolved=visit(initial,[],root.receipt.smallest_support,root.receipt.smallest_options);
 console.log(JSON.stringify({id,unresolved,max_new_children:budget,new_children:newChildren}));
}
