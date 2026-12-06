import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {inputs} from '../search-optional.mjs';
import {primaryPhysical,rootedPrior,extendPhysical} from './verify-primary-physical-third.mjs';
import {directPhysical,localLineFlags,auditDirect} from './verify-local-fourth.mjs';
import {survivingMandatoryDomain} from './verify-next-domain.mjs';
import {filterNativeUniverse} from '../../filter-all-original-supports.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';
import {prepareNativeGeometry,arcCensus} from './native-arc-consistency.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const digest=b=>createHash('sha256').update(b).digest('hex');

export function arcPhysicalRoot(g,base,hosts,prior,bank,geometry,ops) {
 const x=ops.extend(g,base,hosts,ops);if(!x.flags)return {receipt:{status:'excluded_direct',physical:x.certificate}};
 let choices=null;
 const tapped=(g,opt)=>{const r=ops.filter(g,opt);choices=r.buckets;return r;};
 const domain=ops.gather(g,hosts,x.flags,prior,bank,tapped,ops.capacity,ops.verifyCapacity);
 const s=domain.receipt.mandatory_support,B=choices.map((a,i)=>new Set(i===s?domain.receipt.retained:a.map(r=>r.id)));
 const arc=ops.arc(g,geometry,bank,...hosts,B);
 const ids=arc.remaining.map(x=>x.length),min=ids.map((n,i)=>[n,i]).filter(([,i])=>!domain.receipt.settled[i]).sort((a,b)=>a[0]-b[0]||a[1]-b[1])[0][1];
 return {flags:x.flags,negative:domain.negative,receipt:{status:arc.empty_supports.length?'excluded_mandatory':'bounded',physical:x.certificate,
   signed_sha256:ops.digest(domain.negative),after_physical:domain.receipt,arc_after_fixed:arc.after_fixed,arc_rounds:arc.rounds,
   remaining_counts:ids,remaining_all_options:arc.remaining,empty:arc.empty_supports,smallest_support:min,smallest_options:arc.remaining[min]}};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
 const p=process.argv[2];if(!p)throw Error('Supply a receipt relative to this source.');
 const r=read(p),k=r.primary,i=r.original_case,E=inputs(k),g={...E.G,F:3481,D:E.baseDefects};
 const sec=read('../../primary-'+k+'-native-35.json').cases[i],{bits,bank}=rootedPrior(k,g);
 const fixed=[E.primary,sec.cells],prepared=prepareNativeGeometry(g,bank),ops={extend:extendPhysical,direct:directPhysical,local:localLineFlags,audit:auditDirect,digest,
   arc:arcCensus,gather:survivingMandatoryDomain,filter:filterNativeUniverse,capacity:testTwoHosts,verifyCapacity:verifyTwoHostPencil};
 const got=arcPhysicalRoot(g,primaryPhysical(k),fixed,bits,bank,prepared,ops);
 assert.deepEqual(got.receipt,r.receipt);
 console.log(JSON.stringify({primary:k,original:i,outcome:got.receipt.status,empty:got.receipt.empty,smallest:got.receipt.smallest_support,residual:got.receipt.smallest_options}));
}
