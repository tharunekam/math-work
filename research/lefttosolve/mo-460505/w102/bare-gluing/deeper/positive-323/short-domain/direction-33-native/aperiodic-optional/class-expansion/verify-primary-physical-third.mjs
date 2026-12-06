import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
import {applyOrderedPhysicalDelta} from './verify-physical-delta.mjs';
import {fixedNativeInputs,survivingMandatoryDomain} from './verify-next-domain.mjs';
import {directPhysical,auditDirect,localLineFlags} from './verify-local-fourth.mjs';
import {solveMarkedIntersection} from '../../fragment-intersection/search-fragment-intersections.mjs';
import {verifyMarkedLeaf} from '../../fragment-intersection/verify-fragment-contradiction.mjs';
import {inputs} from '../search-optional.mjs';
import {filterNativeUniverse} from '../../filter-all-original-supports.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const digest=b=>createHash('sha256').update(b).digest('hex');

export function primaryPhysical(k) {
  const base=read('../../primary-'+k+'-physical-delta.json');
  const extra=read('./primary-'+k+'-physical.json').result, flags=new Uint8Array(3481*2187);
  for(const start of [0,1150,2300,3450]){
    const r=read('../../../bare-physical-flags-'+start+'.json');
    const bytes=inflateSync(Buffer.from(r.flags_zlib_base64,'base64'));
    assert.equal(digest(bytes),r.sha256); flags.set(bytes,start*2187);
  }
  assert.equal(digest(flags),base.bare_shard_aggregate_sha256);
  const overlay=read('../../../../nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json');
  for(const i of overlay.new_exterior_indices){assert.notEqual(flags[i],1);flags[i]=2;}
  applyOrderedPhysicalDelta(flags,base.delta_base64,'both');assert.equal(digest(flags),base.flags_sha256);
  applyOrderedPhysicalDelta(flags,extra.ordered_new_exteriors_base64,'outside');assert.equal(digest(flags),extra.full_flags_sha256);
  return flags;
}

export function rootedPrior(k,g) {
  const original=fixedNativeInputs(k),bits=original.prior;
  const mark=(d,t)=>{for(const a of[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){const m=2187*a+t;bits[m>>3]|=1<<(m&7);}};
  for(const [d,t]of read('./unconditional-51-crosswalk.json').rows)mark(d,t);
  mark(112,1959);
  const bank=original.bank.filter(r=>!(r.support===19&&r.id===672));
  const complete=read('./fixed-binary-1664/case-019-third/complete-root.json'),j=k===1660?0:1;
  assert.equal(digest(bits),complete.primary_sha256[j]);assert.equal(bank.length,complete.conditional_native_remaining[j]);
  return {bits,bank};
}

export function extendPhysical(g,base,hosts,ops) {
  const raw=ops.direct(g,base,hosts);
  if(raw.status==='excluded')return {certificate:{status:'join_contradiction',checked:ops.audit(g,base,hosts,raw),proof:raw}};
  const local=ops.local(g,base,hosts,raw.strengthened);
  return {flags:local.flags,certificate:{status:'bounded',positive:raw.additional,exterior:local.added,
    edges:local.edges,merges:local.merges,physical_hash:ops.digest(local.flags)}};
}

export function conditionThird(g,parent,third,bank,prior,ops) {
  const hosts=[...parent.hosts,third.cells],r=extendPhysical(g,parent.flags,hosts,ops);
  const result={third:[third.support,third.id],third_cells:third.cells,direct:r.certificate};
  if(!r.flags){ result.status='excluded_join';return result; }
  const marks=Array.from({length:g.F},()=>[]);for(let f=0;f<g.F;f++)for(let x=0;x<g.N;x++)if(r.flags[f*g.N+x]===1)marks[f].push(x);
  const signed=g.D.slice();for(const[d,t]of third.cells)signed[d]=signed[g.opp[d]]=t;
  const env={G:g,bare:r.flags,positives:marks,primary:hosts[0],secondary:hosts[1],baseDefects:signed,p1Outside:new Set(),negative:prior};
  const crossed=ops.solve(env,0,0);if(crossed.status==='excluded'){
    result.status='excluded_plane_intersection';result.trace=crossed;result.replay=ops.verify(env,crossed);return result;
  }
  const d=ops.gather(g,hosts,r.flags,prior,bank,ops.filter,ops.capacity,ops.verifyCapacity);
  result.status=d.receipt.retained.length?'bounded_fourth':'excluded_fourth';result.translated=crossed;
  result.signed_hash=ops.digest(d.negative);result.fourth=d.receipt;return result;
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [proof]=process.argv.slice(2);if(!proof)throw Error('Supply a receipt relative to the source directory.');
 const r=read(proof),k=r.primary,E=inputs(k),g={...E.G,F:3481,D:E.baseDefects};
 const {bits,bank}=rootedPrior(k,g),index=r.original_case,root=read('../../primary-'+k+'-native-35.json').cases[index];
 const hosts=[E.primary,root.cells],ops={direct:directPhysical,audit:auditDirect,local:localLineFlags,digest,
   solve:solveMarkedIntersection,verify:verifyMarkedLeaf,gather:survivingMandatoryDomain,filter:filterNativeUniverse,capacity:testTwoHosts,verifyCapacity:verifyTwoHostPencil};
 const start=extendPhysical(g,primaryPhysical(k),hosts,ops);assert.deepEqual(start.certificate,r.parent);
 const known=read('./fixed-binary-'+k+'/next-'+String(index).padStart(3,'0')+'.json');
 assert.equal(known.third.mandatory_support,r.result.third[0]);assert.ok(known.third.retained.includes(r.result.third[1]));
 const h=bank.find(row=>row.support===r.result.third[0]&&row.id===r.result.third[1]);
 assert.ok(h&&start.flags);const actual=conditionThird(g,{flags:start.flags,hosts},h,bank,bits,ops);assert.deepEqual(actual,r.result);
 console.log(JSON.stringify({primary:k,original:index,third:r.result.third,status:actual.status,fourth:actual.fourth?.retained}));
}
