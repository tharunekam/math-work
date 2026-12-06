import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {inputs} from '../search-optional.mjs';
import {primaryPhysical,rootedPrior,extendPhysical} from './verify-primary-physical-third.mjs';
import {directPhysical,localLineFlags,auditDirect} from './verify-local-fourth.mjs';
import {filterNativeUniverse} from '../../filter-all-original-supports.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';
import {survivingMandatoryDomain} from './verify-next-domain.mjs';
import {prepareNativeGeometry,arcCensus} from './native-arc-consistency.mjs';
import {arcPhysicalRoot} from './verify-native-arc-root.mjs';
import {solveMarkedIntersection} from '../../fragment-intersection/search-fragment-intersections.mjs';
import {verifyMarkedLeaf} from '../../fragment-intersection/verify-fragment-contradiction.mjs';

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const digest=b=>createHash('sha256').update(b).digest('hex');

export function advanceArcChild(g,state,row,bank,prepared,ops) {
 const hosts=[...state.hosts,row.cells],local=ops.extend(g,state.flags,hosts,ops);
 const rec={id:[row.support,row.id],table:row.cells,physical:local.certificate};
 if(!local.flags){rec.status='excluded_join';return {receipt:rec};}
 const positives=Array.from({length:g.F},()=>[]);
 for(let f=0;f<g.F;f++)for(let x=0;x<g.N;x++)if(local.flags[f*g.N+x]===1)positives[f].push(x);
 const known=g.D.slice();for(const H of hosts.slice(2))for(const[d,t]of H)known[d]=known[g.opp[d]]=t;
 const env={G:g,bare:local.flags,positives,primary:hosts[0],secondary:hosts[1],baseDefects:known,p1Outside:new Set(),negative:state.negative};
 const crossed=ops.solve(env,0,0);if(crossed.status==='excluded'){
   rec.status='excluded_intersection';rec.trace=crossed;rec.verified=ops.verify(env,crossed);return {receipt:rec};}
 let choices=null;const capture=(geo,args)=>{const q=ops.filter(geo,args);choices=q.buckets;return q;};
 const branchBank=bank.filter(r=>state.universe[r.support].has(r.id));
 const raw=ops.gather(g,hosts,local.flags,state.negative,branchBank,capture,ops.capacity,ops.verifyCapacity);
 const min=raw.receipt.mandatory_support,sets=choices.map((v,i)=>new Set(i===min?raw.receipt.retained:v.map(r=>r.id)));
 // The two compulsory vector hosts suffice for these arc constraints. All later hosts
 // have already filtered every domain in the full per-host physical projection above.
 const arc=ops.arc(g,prepared,bank,hosts[0],hosts[1],sets);
 const sizes=arc.remaining.map(v=>v.length),order=sizes.map((n,i)=>[n,i]).filter(([,i])=>!raw.receipt.settled[i]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
 if(!order.length)throw Error('All 36 supports settled; separate global witness check required');
 rec.status=arc.empty_supports.length?'excluded_domain':'bounded';rec.forward=raw.receipt;rec.translated=crossed;
 rec.signed=ops.digest(raw.negative);rec.arc_rounds=arc.rounds;rec.counts=sizes;rec.empty=arc.empty_supports;
 rec.next_support=order[0][1];rec.next=arc.remaining[rec.next_support];
 const next={flags:local.flags,negative:raw.negative,hosts,universe:arc.remaining.map(a=>new Set(a))};
 return {receipt:rec,state:next};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
 const rel=process.argv[2];if(!rel)throw Error('Supply a receipt relative to this source.');const r=read(rel),k=r.primary,index=r.original_case;
 const E=inputs(k),g={...E.G,F:3481,D:E.baseDefects},sec=read('../../primary-'+k+'-native-35.json').cases[index],hosts=[E.primary,sec.cells];
 const {bits,bank}=rootedPrior(k,g),prepared=prepareNativeGeometry(g,bank);
 const ops={extend:extendPhysical,direct:directPhysical,local:localLineFlags,audit:auditDirect,digest,arc:arcCensus,
   solve:solveMarkedIntersection,verify:verifyMarkedLeaf,gather:survivingMandatoryDomain,filter:filterNativeUniverse,capacity:testTwoHosts,verifyCapacity:verifyTwoHostPencil};
 const root=arcPhysicalRoot(g,primaryPhysical(k),hosts,bits,bank,prepared,ops);
 const rootRec=read('./fixed-binary-'+k+'/arc-root-'+String(index).padStart(3,'0')+'.json');assert.deepEqual(rootRec.receipt,root.receipt);
 let state={flags:root.flags,negative:root.negative,hosts,universe:root.receipt.remaining_all_options.map(a=>new Set(a))};
 let required=root.receipt.smallest_support,opts=root.receipt.smallest_options;
 for(const [i,[sup,id]] of r.path.entries()) {
   assert.equal(required,sup);assert.ok(opts.includes(id));const row=bank.find(a=>a.support===sup&&a.id===id);assert.ok(row);
   const z=advanceArcChild(g,state,row,bank,prepared,ops);
   if(i+1===r.path.length){assert.deepEqual(z.receipt,r.leaf);console.log(JSON.stringify({path:r.path,status:z.receipt.status}));}
   else{assert.equal(z.receipt.status,'bounded');state=z.state;required=z.receipt.next_support;opts=z.receipt.next;}
 }
}
