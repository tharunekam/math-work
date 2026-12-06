import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {inputs} from '../search-optional.mjs';
import {primaryPhysical,extendPhysical} from './verify-primary-physical-third.mjs';
import {local153} from './signed-native-after-153.mjs';
import {directPhysical,auditDirect,localLineFlags} from './verify-local-fourth.mjs';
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

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
 const rel=process.argv[2];if(!rel)throw Error('Supply a root or child receipt relative to this source.');
 const report=read(rel),k=report.primary,index=report.original_case;
 const current=read('./remaining-after-153.json').primary_models.find(m=>m.primary===k).unclassified.find(r=>r[0]===index);
 assert.ok(current&&['local','local_after_64_census'].includes(current[2]));
 const E=inputs(k),g={...E.G,F:3481,D:E.baseDefects},frozen=local153(k,g),bank=frozen.bank;
 const sec=read('../../primary-'+k+'-native-35.json').cases[index],hosts=[E.primary,sec.cells],geometry=prepareNativeGeometry(g,bank);
 assert.equal(current[1],sec.unconditioned_row[1]);
 const ops={extend:extendPhysical,direct:directPhysical,local:localLineFlags,audit:auditDirect,digest,arc:arcCensus,gather:survivingMandatoryDomain,
   filter:filterNativeUniverse,capacity:testTwoHosts,verifyCapacity:verifyTwoHostPencil,solve:solveMarkedIntersection,verify:verifyMarkedLeaf};
 const base=arcPhysicalRoot(g,primaryPhysical(k),hosts,frozen.mask,bank,geometry,ops);
 if(!report.path){assert.deepEqual(base.receipt,report.receipt);console.log(JSON.stringify({k,index,status:base.receipt.status,next:base.receipt.smallest_options}));}
 else{
  const recorded=read('./after-153/'+k+'-'+String(index).padStart(3,'0')+'/root.json');assert.deepEqual(recorded.receipt,base.receipt);
  let state={hosts,flags:base.flags,negative:base.negative,universe:base.receipt.remaining_all_options.map(a=>new Set(a))},required=base.receipt.smallest_support,options=base.receipt.smallest_options;
  for(const [j,[support,id]]of report.path.entries()){
   assert.equal(required,support);assert.ok(options.includes(id));const row=bank.find(r=>r.support===support&&r.id===id);assert.ok(row);
   const result=advanceArcChild(g,state,row,bank,geometry,ops);
   if(j+1===report.path.length){assert.deepEqual(report.leaf,result.receipt);console.log(JSON.stringify({k,index,path:report.path,status:result.receipt.status}));}
   else{assert.equal(result.receipt.status,'bounded');required=result.receipt.next_support;options=result.receipt.next;state=result.state;}
  }
 }
}
