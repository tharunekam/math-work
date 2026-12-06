import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {physicalSignedCase} from './verify-physical-delta.mjs';
import {fixedNativeInputs} from './verify-next-domain.mjs';
import {inputs} from '../search-optional.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const k=1664,i=19,source=read('./fixed-binary-1664/next-019.json'),results=read('./fixed-binary-1664/capacity-019-all56.json'),
 flags=physicalSignedCase(k,i),E=inputs(k),g=E.G,first=E.primary,second=read('../../primary-1664-native-35.json').cases[i].cells,{bank}=fixedNativeInputs(k);
assert.equal(source.third.mandatory_support,0);assert.equal(source.third.candidates.length,56);assert.deepEqual(source.third.candidates,results.initial);
assert.equal(createHash('sha256').update(flags).digest('hex'),results.physical_ledger);
const positive=[],retained=[];for(const id of results.initial){
 const row=bank.find(r=>r.support===0&&r.id===id);assert.ok(row);
 const args={...g,F:3481,native:E.baseDefects,flags,primary:first,secondary:second,additionalHosts:[row.cells],extra:[]};
 const proof=testTwoHosts(args);if(proof.reason==='capacity'){const n=verifyTwoHostPencil({...args,witness:proof});positive.push({id,physical_joins:n,proof});}
 else{assert.equal(proof.reason,'bounded');retained.push(id);}
}
assert.deepEqual(results.excluded,positive);assert.deepEqual(results.retained,retained);
console.log(JSON.stringify({original_case:i,support:0,candidates:results.initial.length,physically_excluded:positive.length,remaining:retained}));
