import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {readLocal, sha, prepareRoot, ops, extendPhysical, makeEnvironment,
  solveMarkedIntersection, verifyMarkedLeaf} from '../verify.mjs';

const [mode, preFile, idArg, output] = process.argv.slice(2);
assert.ok(['check','search'].includes(mode), 'check PRE.json ID LEAVES.json or search PRE.json ID OUTPUT.json');
const read = file => JSON.parse(readFileSync(file,'utf8'));
const id = Number(idArg), pre = read(preFile).items.find(q => q.id === id);
const domain = readLocal('./third/boundaries.json').find(q => q.id === id);
const corpus = readLocal('./complete.json');
const pair = corpus.records.find(q => q.id === id);
assert.ok(pair?.status === 'unclassified' && pre && domain);
assert.equal(pre.support, domain.support);
assert.deepEqual(pre.dependent_worlds, domain.worlds);
assert.equal(pre.source_count, domain.ids.length);
assert.deepEqual([...pre.base_rejected.map(r=>r[1]),...pre.conditional_rejected.map(r=>r[0]),
  ...pre.remaining].sort((a,b)=>a-b), domain.ids);
const args = [[24,id],...domain.ids.map(i=>[domain.support,i])];
const {g,bank,flags,primary,negative} = prepareRoot(args);
const tables = new Map(bank.map(r=>[r.support+':'+r.id,r.cells]));
assert.deepEqual(tables.get('24:'+id),pair.table);
const second = pair.table;
const p = extendPhysical(g,flags,[primary,second],ops);
assert.deepEqual(p.certificate,pair.physical);
assert.ok(p.flags);
const cell = (f,x) => p.flags[f*g.N+x];
const arms = (d,t) => new Set([d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]);
for (const [d,t,n] of corpus.signed_inference.representatives) {
  let changed = 0;
  for (const a of arms(d,t)) {
    const c = a*g.N+t;
    if (!(negative[c>>3] & 1<<(c&7))) { negative[c>>3] |= 1<<(c&7); changed++; }
  }
  assert.equal(changed,n);
}
assert.equal(sha(negative),corpus.signed_inference.sha256);
function checkReason(row, reason) {
  const table = new Map(row), [kind,d,t,...w] = reason;
  if (kind === 'forbidden') {
    assert.equal(table.get(d),t);
    const c=d*g.N+t; assert.ok(negative[c>>3] & 1<<(c&7)); return;
  }
  assert.equal(kind,'third_in_nonvector_coset');
  const [f,x,y,z] = w;
  assert.equal(new Set([x,y,z]).size,3);
  for(const x0 of [x,y,z]) assert.equal(cell(f,x0),1);
  const axes = [g.rep[g.sub(x,y)],g.rep[g.sub(y,z)],g.rep[g.sub(x,z)]];
  assert.ok(axes.every(a=>table.has(a)) && axes.includes(d));
  assert.equal(g.add(x,g.add(y,z)),t);
  assert.notEqual(table.get(d),t);
}
for(const [s,i,reason] of pre.base_rejected) {
  assert.equal(s,pre.support); checkReason(tables.get(s+':'+i),reason);
}
for(const [i,[f,x,y,d,t,z]] of pre.conditional_rejected) {
  const row = tables.get(pre.support+':'+i);
  assert.ok(x!==y && row.some(([a,u])=>u===t&&arms(a,u).has(d)));
  assert.equal(d,g.rep[g.sub(x,y)]); assert.equal(g.add(x,g.add(y,z)),t);
  assert.deepEqual([cell(f,x),cell(f,y),cell(f,z)],[1,1,2]);
}
const previous = mode === 'check' ? read(output) : null;
const old = previous?.records ? previous.records.find(r=>r.id===id) : previous;
if(mode==='check') assert.ok(old, 'missing requested completed root');
if(old) {
  assert.equal(old.id,id); assert.equal(old.support,pre.support);
  assert.deepEqual(old.children.map(r=>r.id),pre.remaining);
}
const children=[];
for (const [j,i] of pre.remaining.entries()) {
  const table=tables.get(pre.support+':'+i);
  const state=extendPhysical(g,p.flags,[primary,second,table],ops), expected=old?.children[j];
  const r={id:i,physical:state.certificate};
  if (!state.flags) r.status='excluded_join';
  else if (expected?.status === 'unclassified') r.status='unclassified';
  else {
    const env=makeEnvironment(g,state.flags,primary,second,[table],negative);
    const proof=expected?.trace ?? solveMarkedIntersection(env,0,0);
    if (proof.status==='excluded') {
      r.status='excluded_intersection'; r.trace=proof; r.replay=verifyMarkedLeaf(env,proof);
    } else r.status='unclassified';
  }
  if(expected) assert.deepEqual(r,expected);
  children.push(r);
}
const receipt={id,support:pre.support,children};
if(mode==='search')writeFileSync(output,JSON.stringify(receipt)+'\n',{flag:'wx'});
console.log(JSON.stringify({id,support:pre.support,geometric_domain:domain.ids.length,
  initial_witnesses:pre.base_rejected.length+pre.conditional_rejected.length,
  physical_children:children.length,retained:children.filter(r=>r.status==='unclassified').map(r=>r.id)}));
