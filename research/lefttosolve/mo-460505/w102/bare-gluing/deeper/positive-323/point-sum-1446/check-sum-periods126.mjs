import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
const [periodFile,corpusFile,canonicalFile,conditionalFile,output,translatedFile] = process.argv.slice(2);
const {makeVectorAlgebra,stabilizedSearch,verifyStableCertificate,defectsOfSample} = await import(pathToFileURL(resolve(periodFile)).href);
const data=JSON.parse(readFileSync(corpusFile,'utf8'));
const src=readFileSync(canonicalFile),cond=readFileSync(conditionalFile);
const ground=defectsOfSample(data.sample_record),A=makeVectorAlgebra(),d=1446;
const compiled=JSON.parse(readFileSync(translatedFile));
const facts=[...new Set([...data.excluded_short_directions,1446,...compiled.additional_forbidden_shorts])].sort((a,b)=>a-b);
assert.equal(facts.length,126);assert.equal(new Set(facts).size,126);
const raw=JSON.parse(src),c=JSON.parse(cond);
const hash=v=>createHash('sha256').update(v).digest('hex');
assert.equal(c.canonical_input_sha256,hash(src));assert.deepEqual(c.sum_range_half_open,raw.sum_range_half_open);
assert.deepEqual(c.rows.map(v=>v.sum),raw.rows.filter(x=>x[2]==='survived').map(v=>v[0]));
const todo=c.rows.filter(v=>v.status==='UNRESOLVED');const rows=[];
for(const {sum:t,third:z}of todo){
  assert.equal(z,A.sub[t*A.V+d]);const pts=[0,d,z];const D=new Map(ground);
  for(const x of pts)for(const y of pts)if(x!==y){
    const dir=A.sub[x*A.V+y];if(D.has(dir))assert.equal(D.get(dir),t);D.set(dir,t);
  }
  const signs=[...D].sort((a,b)=>a[0]-b[0]);
  const result=stabilizedSearch(signs,facts,[],A);
  if(result.bare){
    const evidence=verifyStableCertificate(signs,facts,-1,result.bare);
    rows.push({sum:t,third:z,status:'EXCLUDED',certificate:result.bare,independent_replay:evidence});
  }else rows.push({sum:t,third:z,status:'UNRESOLVED',triangle_representatives_checked:result.baselines});
  if(global.gc)global.gc();
}
const doc={sample:323,direction:d,sum_range_half_open:raw.sum_range_half_open,canonical_sha256:hash(src),conditional_sha256:hash(cond),
  verified_stabilizer_source:'d53217b0496584984263ae3d125fccd36de61de1',direct_nonshort_commit:'190d146d855dcfecfcea94ead9f7d288c0231e00',
  short_1446_exclusion:'d42e31c1fb3e546d58d097bb1735dc4cd51351e9',short_320_exclusion:'d3ed26cd97ebc1fba223c38648b4bebdcd533a5b',
  translated_nonshort_commit:'d8cd1f1271db0a0ebe78e55b997294de93115565',nonshort_count:facts.length,known_conditional_survivors:todo.length,stabilized_exclusions:rows.filter(x=>x.status==='EXCLUDED').length,
  rows,ambient_completion_proved:false};
writeFileSync(output,JSON.stringify(doc)+'\n');
console.log('Stabilized',doc.sum_range_half_open,doc.known_conditional_survivors,doc.stabilized_exclusions);
