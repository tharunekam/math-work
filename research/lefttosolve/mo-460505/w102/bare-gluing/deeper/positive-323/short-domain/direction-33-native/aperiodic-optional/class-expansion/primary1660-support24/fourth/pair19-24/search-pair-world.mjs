import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { prepareRoot, extendPhysical, ops, sha, makeEnvironment, verifyMarkedLeaf, solveMarkedIntersection } from '../../verify.mjs';

const parent = new URL('../../', import.meta.url);
const read = (file) => JSON.parse(readFileSync(new URL(file,parent),'utf8'));
const world=Number(process.argv[2]), target=process.argv[3];
if (!Number.isInteger(world) || !target) throw Error('usage: search-pair-world.mjs WORLD OUTPUT');
const records = Array.from({length:13},(_,i)=>read('fourth/pair19-24/direct-'+String(i*100).padStart(4,'0')+'.json')).flatMap(q=>q.records);
const cases = records.filter(r=>r.world===world && r.record.status==='no_direct_contradiction');

if (!cases.length) throw Error('empty starting domain');
const required = [...new Set(cases.flatMap(r=>r.keys))].map(k=>k.split(':').map(Number));
const {g,flags,bank,primary,negative}=prepareRoot(required);
assert.equal(sha(flags),'794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954');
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
assert.equal(sha(negative),'fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c');
const tables=new Map(bank.map(r=>[r.support+':'+r.id,r.cells]));
const secondary=tables.get(cases[0].keys[2]);
const state=extendPhysical(g,flags,[primary,secondary],ops);
assert.ok(state.flags,'previously accepted support-19 host unexpectedly inconsistent');
const output={specimen:323,condition:[1297,33],world,
  geometry_baseline:sha(flags),signed_baseline:sha(negative),
  prior_pair_ranges:'d6437069aebbdbcded425cde34a9042fa5dffda7',original19:state.certificate,results:[],open:[]};
for(const entry of cases){
  const third=tables.get(entry.keys[1]);
  const next=extendPhysical(g,state.flags,[primary,secondary,third],ops);
  const r={keys:entry.keys,physical:next.certificate};
  if(next.flags){
    const env=makeEnvironment(g,next.flags,primary,secondary,[third],negative);
    r.intersection=solveMarkedIntersection(env,0,0);
    r.replay=r.intersection.status==='excluded'?verifyMarkedLeaf(env,r.intersection):null;
    if(!r.replay)output.open.push(entry.keys[1]);
  }
  output.results.push(r);
}
writeFileSync(target,JSON.stringify(output)+'\n',{flag:'wx'});
console.log(JSON.stringify({world,alternatives:cases.length,open:output.open}));
