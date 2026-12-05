import assert from 'node:assert/strict';
import {existsSync,mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {completePrimary} from './verify-native-signed-closure.mjs';
import {binaryRound} from './verify-all-lines.mjs';
import {fixedNativeInputs,survivingMandatoryDomain} from './verify-next-domain.mjs';
import {filterNativeUniverse} from '../../filter-all-original-supports.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [inputs,v,directory,...raw]=process.argv.slice(2),k=Number(v),ids=raw.map(Number);
 if(!inputs||!directory||![1660,1664].includes(k)||!ids.length||new Set(ids).size!==ids.length)
  throw Error('Usage: node advance-next-domain.mjs INPUTS PRIMARY CASE_DIRECTORY CASE_IDS...');
 const available=read('original-domain-crosswalk.json').remaining.find(m=>m.primary===k).unclassified_case_index_and_row;
 const allowed=new Set(available.map(p=>p[0])),closed=read('after-original-85.json'),reserved=read('../../hosted-tail/requests/first-census.json');
 if(k===closed.primary)allowed.delete(closed.case_index);
 if(k===reserved.source_primary)for(const i of reserved.indices)allowed.delete(i);
 if(ids.some(i=>!Number.isInteger(i)||!allowed.has(i)))throw Error('Closed or separately reserved original case');
 const {g,state,primary}=completePrimary(inputs,k),{bank,prior}=fixedNativeInputs(k),cases=read('../../primary-'+k+'-native-35.json').cases;
 mkdirSync(directory,{recursive:true});
 for(const i of ids){
  const tag=String(i).padStart(3,'0'),source=join(directory,'case-'+tag+'.json'),target=join(directory,'next-'+tag+'.json');
  if(!existsSync(source))throw Error('Generate the signed waves first: '+source);
  const old=JSON.parse(readFileSync(source));assert.equal(old.primary,k);assert.equal(old.original_case,i);assert.deepEqual(old.native_support_and_id,cases[i].unconditioned_row);
  if(old.result.status==='excluded')continue;
  if(existsSync(target)){const previous=JSON.parse(readFileSync(target));assert.equal(previous.primary,k);assert.equal(previous.secondary_index,i);assert.equal(previous.physical_flags,old.result.waves.at(-1).flags);assert.equal(previous.prior_signed,hash(prior));continue;}
  let cur=state;const hosts=[primary,cases[i].cells];
  for(const w of old.result.waves){const h=binaryRound(g,cur.K,cur.flags,hosts,true);assert.equal(h.conflict,undefined);assert.equal(hash(h.flags),w.flags);assert.equal(hash(new Uint8Array(h.K.buffer)),w.classes);cur=h;}
  const earlier=k===1660&&[35,36,37].includes(i)?read('../../ambient-pencils/native-domains/1660-'+tag+'.json'):null;
  const used=earlier?bank.filter(row=>row.support!==earlier.examined_support||earlier.passed.includes(row.id)):bank;
  const x=survivingMandatoryDomain(g,hosts,cur.flags,prior,used,filterNativeUniverse,testTwoHosts,verifyTwoHostPencil);
  const data={sample:323,condition:[1297,33],primary:k,secondary_index:i,secondary_native:cases[i].unconditioned_row,prior_signed:hash(prior),prior_native_rows:bank.length,previous_support_cut:earlier?[earlier.examined_support,earlier.passed]:null,physical_flags:hash(cur.flags),physical_classes:hash(new Uint8Array(cur.K.buffer)),signed_with_conditional_exteriors:hash(x.negative),third:x.receipt,status:x.receipt.retained.length?'held':'excluded'};
  writeFileSync(target,JSON.stringify(data)+'\n',{flag:'wx'});console.log(JSON.stringify({primary:k,case:i,status:data.status,support:x.receipt.mandatory_support,retained:x.receipt.retained}));
 }
}
