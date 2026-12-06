import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {completePrimary} from './verify-native-signed-closure.mjs';
import {binaryRound,inspectBinary} from './verify-all-lines.mjs';
import {fixedNativeInputs,survivingMandatoryDomain} from './verify-next-domain.mjs';
import {solveMarkedIntersection} from '../../fragment-intersection/search-fragment-intersections.mjs';
import {verifyMarkedLeaf} from '../../fragment-intersection/verify-fragment-contradiction.mjs';
import {filterNativeUniverse} from '../../filter-all-original-supports.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');
export function evaluateThird(g,base,hosts,prior,bank,ops){const{round,inspect,hash,solve,verify,gather,filter,capacity,checkCapacity}=ops,[primary,secondary,third]=hosts;let S=base;const waves=[];for(let j=0;j<6;j++){const n=round(g,S.K,S.flags,hosts),w={edges:n.edges,merges:n.merges};if(n.conflict){w.conflict=n.conflict;w.physical_steps=inspect(g,S.K,S.flags,hosts,n.conflict);waves.push(w);return {status:'excluded_signed',waves};}Object.assign(w,{positive:n.positive,negative:n.negative,flags:hash(n.flags),classes:hash(new Uint8Array(n.K.buffer))});waves.push(w);S=n;if(!n.positive)break;}
 const positives=Array.from({length:g.F},()=>[]);for(let i=0;i<S.flags.length;i++)if(S.flags[i]===1)positives[Math.floor(i/g.N)].push(i%g.N);
 const extra=g.D.slice();for(const[d,t]of third)extra[d]=extra[g.opp[d]]=t;const env={G:g,bare:S.flags,positives,primary,secondary,baseDefects:extra,p1Outside:new Set(),negative:prior},proof=solve(env,0,0);
 if(proof.status==='excluded')return {status:'excluded_translated',waves,geometric_proof:proof,replay:verify(env,proof)};
 const f=gather(g,hosts,S.flags,prior,bank,filter,capacity,checkCapacity);
 return {status:f.receipt.retained.length?'bounded_fourth':'excluded_fourth',waves,translated_bound:proof,fourth:f.receipt,physical_signed_sha256:hash(f.negative)};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [dir,v,sec,...files]=process.argv.slice(2),k=Number(v),index=Number(sec);
 if(!dir||![1660,1664].includes(k)||!files.length)throw Error('Usage: node verify-extended-third.mjs INPUTS PRIMARY ORIGINAL_CASE RECEIPT_FILES...');
 const {g,state,primary}=completePrimary(dir,k),{bank,prior}=fixedNativeInputs(k),tag=String(index).padStart(3,'0'),root=read('./fixed-binary-'+k+'/case-'+tag+'.json'),domain=read('./fixed-binary-'+k+'/next-'+tag+'.json'),
 second=read('../../primary-'+k+'-native-35.json').cases[index].cells;let base=state;
 for(const w of root.result.waves){const h=binaryRound(g,base.K,base.flags,[primary,second],true);assert.equal(h.conflict,undefined);assert.equal(hash(h.flags),w.flags);assert.equal(hash(new Uint8Array(h.K.buffer)),w.classes);base=h;}
 for(const name of files){
  const rec=JSON.parse(readFileSync(name));assert.equal(rec.primary,k);assert.equal(rec.secondary_index,index);assert.ok(domain.third.retained.includes(rec.third_id));assert.equal(domain.third.mandatory_support,rec.third_support);
  const third=bank.find(r=>r.support===rec.third_support&&r.id===rec.third_id);assert.deepEqual(third.cells,rec.third_table);
  const ops={round:binaryRound,inspect:inspectBinary,hash,solve:solveMarkedIntersection,verify:verifyMarkedLeaf,gather:survivingMandatoryDomain,filter:filterNativeUniverse,capacity:testTwoHosts,checkCapacity:verifyTwoHostPencil};
  const replay=evaluateThird(g,base,[primary,second,third.cells],prior,bank,ops);assert.deepEqual(replay,rec.proof);
  console.log(JSON.stringify({primary:k,root:index,third:rec.third_id,status:replay.status,fourth:replay.fourth?.retained}));
 }
}
