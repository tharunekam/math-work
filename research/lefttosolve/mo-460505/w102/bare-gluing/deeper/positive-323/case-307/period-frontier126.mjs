import assert from 'node:assert/strict';
import {readFileSync,writeFileSync,mkdirSync,existsSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
const [kernelPath,corpusPath,tablesFile,output,translatedFile,caseDir]=process.argv.slice(2);
const {makeVectorAlgebra,stabilizedSearch,verifyStableCertificate} = await import(pathToFileURL(resolve(kernelPath)).href);
const A=makeVectorAlgebra(),corpus=JSON.parse(readFileSync(corpusPath)),records=JSON.parse(readFileSync(tablesFile));
const extra=JSON.parse(readFileSync(translatedFile));
const forbidden=[...new Set([...corpus.excluded_short_directions,1446,...extra.additional_forbidden_shorts])].sort((a,b)=>a-b);
mkdirSync(caseDir,{recursive:true});
assert.equal(new Set(forbidden).size,126);
const results=[];
for(const r of records) {
    const part=caseDir+'/'+r.prefix_sha256+'.json';
    if(existsSync(part)){const got=JSON.parse(readFileSync(part));assert.equal(got.prefix_sha256,r.prefix_sha256);results.push(got);continue;}
    const source=r.table;assert.equal(r.input_hosts.length,r.case===null?2:3);
    const clash=source.filter(([d,t])=>t===0&&forbidden.includes(d)).map(v=>v[0]);
    if(clash.length){const item={case:r.case,prefix_sha256:r.prefix_sha256,prior:r.prior,input_hosts:r.input_hosts,status:'EXCLUDED_BY_FORBIDDEN_SHORT',clash};results.push(item);writeFileSync(part,JSON.stringify(item)+'\n');continue;}
    const result=stabilizedSearch(source,forbidden,[],A);
    const row={case:r.case,prefix_sha256:r.prefix_sha256,prior:r.prior,input_hosts:r.input_hosts,triangle_representatives_checked:result.baselines};
    if(result.bare) {
        row.status='EXCLUDED';row.certificate=result.bare;row.replay=verifyStableCertificate(source,forbidden,-1,result.bare);
    } else row.status='UNRESOLVED';
    results.push(row);writeFileSync(part,JSON.stringify(row)+'\n');if(global.gc)global.gc();
}
const doc={sample:323,first_host_case:3,second_host_case:307,pinned_node:'8e0d56756bdf65dd632970adb61a535b0fd64d81',
    original_table_sha256:createHash('sha256').update(readFileSync(tablesFile)).digest('hex'),
    physical_stabilizer_kernel:'d53217b0496584984263ae3d125fccd36de61de1',direct_domain:'190d146d855dcfecfcea94ead9f7d288c0231e00',
    extra_rules:['d42e31c1fb3e546d58d097bb1735dc4cd51351e9','d3ed26cd97ebc1fba223c38648b4bebdcd533a5b'],
    translated_nonnative_commit:'d8cd1f1271db0a0ebe78e55b997294de93115565',nonshort_directions:forbidden,remaining_prefixes_examined:records.length,additional_exclusions:results.filter(r=>r.status.startsWith('EXCLUDED')).length,records:results,ambient_completion_proved:false};
writeFileSync(output,JSON.stringify(doc)+'\n');
console.log('Actual 3/307 frontier',doc.remaining_prefixes_examined,doc.additional_exclusions,results.filter(r=>r.status==='EXCLUDED').map(r=>r.case));
