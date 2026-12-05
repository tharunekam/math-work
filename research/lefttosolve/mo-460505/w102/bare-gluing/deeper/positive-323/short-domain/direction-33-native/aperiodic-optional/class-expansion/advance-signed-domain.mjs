import assert from 'node:assert/strict';
import {existsSync,mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {oneSignedBranch,completePrimary} from './verify-native-signed-closure.mjs';
import {binaryRound,inspectBinary} from './verify-all-lines.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const sha=b=>createHash('sha256').update(b).digest('hex');

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [directory,v,output,...raw]=process.argv.slice(2),k=Number(v),ids=raw.map(Number);
 if(!directory||!output||![1660,1664].includes(k)||!ids.length||new Set(ids).size!==ids.length)
  throw Error('Usage: node advance-signed-domain.mjs INPUT_DIRECTORY PRIMARY OUTDIR DISTINCT_CASE_IDS...');
 const sources=read('../../primary-'+k+'-native-35.json').cases,ledger=read('original-domain-crosswalk.json'),extra=read('after-original-85.json'),
 allowed=new Set(ledger.remaining.find(r=>r.primary===k).unclassified_case_index_and_row.map(r=>r[0])),
 hosted=read('../../hosted-tail/requests/first-census.json');
 if(k===extra.primary)allowed.delete(extra.case_index);
 if(k===hosted.source_primary)for(const i of hosted.indices)allowed.delete(i);
 if(ids.some(i=>!Number.isInteger(i)||!allowed.has(i)))throw Error('Case is excluded or reserved by the separate hosted census');
 mkdirSync(output,{recursive:true});
 const {g,state,primary}=completePrimary(directory,k);
 for(const i of ids){const row=sources[i],name=join(output,'case-'+String(i).padStart(3,'0')+'.json');
  if(existsSync(name)){const finished=JSON.parse(readFileSync(name));assert.equal(finished.original_case,i);assert.equal(finished.primary,k);assert.deepEqual(finished.secondary_native??finished.native_support_and_id,row.unconditioned_row);assert.equal(finished.primary_classes,sha(new Uint8Array(state.K.buffer)));assert.equal(finished.primary_flags,sha(state.flags));continue;}
  const result=oneSignedBranch(g,state,[primary,row.cells],binaryRound,inspectBinary,sha,6);
  const rec={specimen:323,condition:[1297,33],primary:k,original_case:i,native_support_and_id:row.unconditioned_row,primary_flags:sha(state.flags),primary_classes:sha(new Uint8Array(state.K.buffer)),result};
  writeFileSync(name,JSON.stringify(rec)+'\n',{flag:'wx'});
  console.log(JSON.stringify({primary:k,original_case:i,status:result.status,waves:result.waves.length}));
 }
}
