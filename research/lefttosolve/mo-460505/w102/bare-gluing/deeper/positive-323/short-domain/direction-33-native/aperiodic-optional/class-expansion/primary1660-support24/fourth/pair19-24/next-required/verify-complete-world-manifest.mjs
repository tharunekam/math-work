/* Rebuild a complete finite native-host proof tree, then run the source-pinned
 * signed-domain and physical-incidence verifier on the single reconstructed packet. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {mkdtempSync,readFileSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';

const here=fileURLToPath(new URL('./',import.meta.url));
const [filename]=process.argv.slice(2);
assert.ok(filename,'usage: node verify-complete-world-manifest.mjs PATH_TO_WORLD_MANIFEST');
const report=JSON.parse(readFileSync(filename,'utf8')), world=report.world;
const plan=JSON.parse(readFileSync(join(here,'plan-455-next-native-supports.json'),'utf8'));
assert.equal(report.specimen,323);
assert.deepEqual(report.assumption,[1297,33]);
const refPlan='6c3744fca689f1eebfccc37dda8b40ef3cf14186';
assert.equal(report.plan,refPlan);
const roots=plan.worlds[world].map(r=>r.keys.join('/'));
const known=new Set(roots),seen=new Set(),nodes=new Map(),groups=[],dictionary=[],ord=new Map();
function digest(algorithm,b){return createHash(algorithm).update(b).digest('hex');}
function blob(b){return createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');}
for(const block of report.verified_blocks){
 const rawBlock=readFileSync(join(here,block.path));assert.equal(blob(rawBlock),block.blob);
 const audit=JSON.parse(rawBlock);assert.equal(audit.world,world);
 for(const receipt of audit.files){
  assert.ok(receipt.path.startsWith('world-'+world+'/')&&!receipt.path.includes('..'));
  const bytes=readFileSync(join(here,receipt.path));
  assert.equal(blob(bytes),receipt.blob);assert.equal(digest('sha256',bytes),receipt.input_sha256);
  const source=JSON.parse(bytes);assert.equal(source.world,world);
  for(const record of source.groups){
   const k=record.original_signed_hosts.join('/');assert.ok(!nodes.has(k),'repeated proof node');
   assert.ok(record.original_signed_hosts.every(x=>Number(x.split(':')[0])!==record.required_support));
   const children=record.after_intersections.map(last=>k+'/'+last);
   assert.equal(new Set(children).size,children.length);
   nodes.set(k,children);
   const rec={...record,rejections:record.rejections.map(([id,ix])=>{
    const value=source.proof_dictionary[ix],key=JSON.stringify(value);
    assert.ok(value);if(!ord.has(key)){ord.set(key,dictionary.length);dictionary.push(value);}
    return [id,ord.get(key)];
   })};groups.push(rec);
  }
 }
}
for(const k of known){
 assert.ok(nodes.has(k),'missing descendant '+k);assert.ok(!seen.has(k));seen.add(k);
 for(const child of nodes.get(k))known.add(child);
}
assert.equal(seen.size,nodes.size,'unexpected proof outside claimed roots');
const top=groups.filter(g=>g.original_signed_hosts.length===3);
assert.equal(top.length,roots.length);
for(const r of plan.worlds[world]){
 const actual=top.find(g=>g.original_signed_hosts.join('/')===r.keys.join('/'));
 assert.ok(actual&&r.required_support===actual.required_support,'frozen first compulsory support');
}
const packet={specimen:323,assumption:[1297,33],world,groups,proof_dictionary:dictionary};
const t=mkdtempSync(join(tmpdir(),'w102-d33-native-tree-'));
try{
 const p=join(t,'combined.json');writeFileSync(p,JSON.stringify(packet));
 const stdout=execFileSync(process.execPath,[join(here,'verify-signed-required-worlds.mjs'),p],{
  encoding:'utf8',maxBuffer:16*1024*1024});
 const replay=JSON.parse(stdout.trim().split('\n').at(-1));
 assert.equal(replay.unresolved.length,0);
 for(const k of ['direct','intersections','direct_joins','subsequent_joins','forced_lines']){
   assert.equal(replay.physical[k],report.full_positive_replay[k]);
 }
 assert.equal(replay.domains.reduce((a,x)=>a+x.raw,0),report.original_native_candidates);
 assert.equal(replay.domains.reduce((a,x)=>a+x.signed,0),report.remaining_signed_candidates);
 console.log(JSON.stringify({world,initial_roots:roots.length,verified_nodes:nodes.size,
  direct:replay.physical.direct,intersections:replay.physical.intersections,
  physical_joins:replay.physical.direct_joins+replay.physical.subsequent_joins,
  unresolved:replay.unresolved}));
}finally{rmSync(t,{recursive:true,force:true});}
