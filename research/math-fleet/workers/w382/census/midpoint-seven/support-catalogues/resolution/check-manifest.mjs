import {readFileSync,readdirSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import assert from 'node:assert/strict';

const bytes=p=>readFileSync(new URL(p,import.meta.url));
const doc=p=>JSON.parse(bytes(p));
const hash=(a,kind='sha256')=>createHash(kind).update(a).digest('hex');
const blob=a=>hash(Buffer.concat([Buffer.from('blob '+a.length+'\0'),a]),'sha1');
const manifest=doc('complete-sources.json');
const expected=[0,26,52].flatMap(i=>doc('../part-'+String(i).padStart(3,'0')+'.json').rows).sort((a,b)=>a.core-b.core);
const files=readdirSync(fileURLToPath(new URL('data/',import.meta.url))).sort();
assert.deepEqual(files,expected.flatMap(r=>['c'+r.core+'.json','c'+r.core+'.varints']).sort());
assert.deepEqual(manifest.rows.map(x=>x.core),expected.map(x=>x.core));
assert.equal(new Set(expected.map(row=>row.core)).size,78);
const sums={bytes:0,derived:0,resolutions:0,words:0};
for(const [i,e] of expected.entries()){
 const row=manifest.rows[i],meta=bytes('data/c'+e.core+'.json'),trace=bytes('data/c'+e.core+'.varints'),r=JSON.parse(meta);
 assert.equal(blob(meta),row.record_blob);assert.equal(blob(trace),row.proof_blob);
 assert.equal(hash(trace),r.sha256);assert.equal(r.sha256,row.sha256);
 assert.equal(r.dimacs_sha256,row.cnf_sha256);assert.equal(trace.length,r.bytes);
 assert.equal(row.bytes,r.bytes);assert.equal(row.derived,r.derived);assert.equal(row.resolutions,r.resolutions);
 assert.deepEqual(r.completions,e.left21);assert.equal(row.words,e.left21.length);
 assert.equal(r.demand,21);assert.deepEqual(r.final_clause,[]);
 for(const k of Object.keys(sums))sums[k]+=row[k];
 if(process.argv.includes('--replay')){
   const result=spawnSync(process.execPath,[fileURLToPath(new URL('replay.mjs',import.meta.url)),String(e.core)],{stdio:'inherit'});
   assert.equal(result.status,0,'failed resolution replay for '+e.core);
 }
}
assert.deepEqual(sums,manifest.totals);
const p=doc('../projection.json');
assert.equal(p.child_patterns,224);assert.equal(p.filtered_child_words,257);assert.equal(p.total_source_words,sums.words);
assert.equal(new Set(p.children.map(x=>x.core)).size,224);
for(const child of p.children){assert.equal(child.core&child.source,child.source);assert.ok(expected.some(e=>e.core===child.source))}
assert.equal(new Set(expected.flatMap(r=>r.left21)).size,958);
const sourceMasks=expected.map(e=>e.core);
const physicalChildren=new Set(p.children.map(c=>c.core));
for(const [core,child] of manifest.private_child_witnesses){
 assert.ok(physicalChildren.has(child));
 assert.deepEqual(sourceMasks.filter(s=>(s&child)===s),[core]);
}
assert.deepEqual(manifest.private_child_witnesses.map(x=>x[0]).sort((a,b)=>a-b),sourceMasks);
console.log(JSON.stringify({cases:expected.length,...sums,children:p.child_patterns,child_words:p.filtered_child_words,all_resolution_steps_replayed:process.argv.includes('--replay')}));
