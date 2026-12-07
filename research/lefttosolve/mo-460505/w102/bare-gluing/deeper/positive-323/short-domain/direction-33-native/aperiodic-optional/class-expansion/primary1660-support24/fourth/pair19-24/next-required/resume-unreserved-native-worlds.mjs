/* Reproduce one unreserved original case from a W102 checkout.
 * Keys use the published native7, native24, native19 order. */
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { codec, enumerate, geometry, loadInputs } from './enumerate-required-native.mjs';
import { screenNext, packGroups } from './native-prefix-step.mjs';
import { ops, prepareRoot, solveMarkedIntersection, verifyMarkedLeaf } from '../../../verify.mjs';

const here=fileURLToPath(new URL('./',import.meta.url));
const lane=new URL('../../../',import.meta.url);
const positive=new URL('../../../../../',lane);
const sha=b=>createHash('sha256').update(b).digest('hex');
const read=p=>JSON.parse(readFileSync(p,'utf8'));
const [wText,atText,destination,...rest]=process.argv.slice(2);
const w=Number(wText),at=Number(atText);
const originalWorlds=[109,146,147,148,149,161,162,163,176,180,181,186,187,192,193,198];
assert.ok(originalWorlds.includes(w)&&Number.isInteger(at)&&at>=0&&at%3===0&&destination&&rest.length===0,
  'usage: node resume-unreserved-native-worlds.mjs WORLD FIRST_ZERO_BASED_MULTIPLE_OF_THREE OUTPUT_DIR');
const planBytes=readFileSync(join(here,'plan-455-next-native-supports.json'));
assert.equal(sha(planBytes),'3cd24e68af5a154384562e4d0cafe1818bc83b56114aa3c804206488a2f2c27b');
const roots=JSON.parse(planBytes).worlds[w].slice(at,at+3);
assert.ok(roots.length>0,'start outside the original world');
const name='range-'+String(at).padStart(2,'0')+'.json';
const published=join(here,'world-'+w,name);
const outdir=resolve(destination),out=join(outdir,'world-'+w,name);
function validated(file) {
  const obj=read(file);
  assert.equal(obj.world,w);
  assert.deepEqual(obj.groups.map(g=>g.original_signed_hosts),roots.map(r=>r.keys));
  assert.deepEqual(obj.groups.map(g=>g.required_support),roots.map(r=>r.required_support));
  console.log(JSON.stringify({world:w,already_recorded:file,sha256:sha(readFileSync(file)),parents:roots.length}));
}
if(existsSync(published)){validated(published);process.exit(0);}
if(existsSync(out)){validated(out);process.exit(0);}
const native=new URL('template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/',positive);
const temp=mkdtempSync(join(tmpdir(),'w102-d33-prefix-'));
const oldBank=process.env.W102_NATIVE_59984;
try {
 if(!oldBank){
  const binary=join(temp,'rows.bin');
  execFileSync('python3',[fileURLToPath(new URL('decode-native-59984.py',native)),
    fileURLToPath(new URL('native-59984-physical.json',native)),binary],{stdio:'inherit'});
  process.env.W102_NATIVE_59984=binary;
 }
 const {g,flags,negative}=prepareRoot([[7,1351]]);
 const input=loadInputs(process.cwd()),G=geometry(input,codec);G.F=g.F;
 const from=p=>read(new URL(p,lane));
 for(const list of [from('complete.json').signed_inference.representatives,
    from('third/first-26-complete.json').additional_orbits,from('third/signed-after-26-638208.json').further_absolute,
    from('bare-forest/conditional-d33-18.json').consequences.map(r=>r.remaining),
    from('bare-forest/conditional-native-binaries.json').new_orbits.map(r=>r.forbidden)]){
  for(const [d,t] of list)for(const a of G.arms(d,t)){const c=a*G.N+t;negative[c>>3]|=1<<(c%8);}
 }
 assert.equal(sha(flags),'794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954');
 assert.equal(sha(negative),'fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c');
 const kit={G,flags,negative,assert,inputs:input,enumerate,direct:ops.direct,
  ops:{auditDirect:ops.audit,localLineFlags:ops.local,solveMarkedIntersection,verifyMarkedLeaf}};
 const packet=packGroups(roots.map(r=>screenNext(kit,w,r)),w);
 mkdirSync(join(outdir,'world-'+w),{recursive:true});
 writeFileSync(out,JSON.stringify(packet)+'\n',{flag:'wx'});
 console.log(JSON.stringify({world:w,output:out,sha256:sha(readFileSync(out)),pending:packet.groups.flatMap(g=>g.after_intersections.map(k=>g.original_signed_hosts.concat(k)))}));
} finally{
 if(oldBank===undefined)delete process.env.W102_NATIVE_59984;
 else process.env.W102_NATIVE_59984=oldBank;
 rmSync(temp,{recursive:true,force:true});
}
