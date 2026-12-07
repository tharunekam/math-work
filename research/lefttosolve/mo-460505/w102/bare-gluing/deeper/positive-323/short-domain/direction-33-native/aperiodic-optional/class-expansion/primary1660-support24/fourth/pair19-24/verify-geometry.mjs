import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { prepareRoot, extendPhysical, ops, sha, makeEnvironment, verifyMarkedLeaf } from '../../verify.mjs';

const parent = new URL('../../', import.meta.url);
const read = (file) => JSON.parse(readFileSync(new URL(file,parent),'utf8'));
const obj = JSON.parse(readFileSync(process.argv[2],'utf8'));
const records = Array.from({length:13},(_,i)=>read('fourth/pair19-24/direct-'+String(i*100).padStart(4,'0')+'.json')).flatMap(q=>q.records);
const cases = records.filter(r=>r.world===obj.world && r.record.status==='no_direct_contradiction');
assert.deepEqual(obj.results.map(r=>r.keys),cases.map(r=>r.keys));
if (!cases.length) throw Error('empty starting domain');
const required = [...new Set(cases.flatMap(r=>r.keys))].map(k=>k.split(':').map(Number));
const {g,flags,bank,primary,negative}=prepareRoot(required);
assert.equal(sha(flags),obj.geometry_baseline);
function mark(d,t) {
  for(const a of new Set([d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]])){
    const i=a*g.N+t; negative[i>>3] |= 1<<(i&7);
  }
}
for(const [d,t] of read('complete.json').signed_inference.representatives)mark(d,t);
for(const [d,t] of read('third/first-26-complete.json').additional_orbits)mark(d,t);
for(const [d,t] of read('third/signed-after-26-638208.json').further_absolute)mark(d,t);
for(const c of read('bare-forest/conditional-d33-18.json').consequences)mark(...c.remaining);
for(const c of read('bare-forest/conditional-native-binaries.json').new_orbits)mark(...c.forbidden);
assert.equal(sha(negative),obj.signed_baseline);
const tables=new Map(bank.map(r=>[r.support+':'+r.id,r.cells]));
const secondary=tables.get(cases[0].keys[2]);
const state=extendPhysical(g,flags,[primary,secondary],ops);
assert.deepEqual(state.certificate,obj.original19);
const open=[];
let direct=0, translated=0, checkedJoins=0;
for(const r of obj.results){
  const third=tables.get(r.keys[1]);
  const x=extendPhysical(g,state.flags,[primary,secondary,third],ops);
  assert.deepEqual(x.certificate,r.physical);
  if(!x.flags){direct++; checkedJoins+=x.certificate.checked;continue;}
  if(r.intersection.status==='excluded'){
    const env=makeEnvironment(g,x.flags,primary,secondary,[third],negative);
    const proof=verifyMarkedLeaf(env,r.intersection);
    assert.deepEqual(proof,r.replay); translated++; checkedJoins+=proof.joins;
  } else open.push(r.keys[1]);
}
assert.deepEqual(open,obj.open);
console.log(JSON.stringify({world:obj.world,choices:cases.length,direct,translated,joins:checkedJoins,open}));
