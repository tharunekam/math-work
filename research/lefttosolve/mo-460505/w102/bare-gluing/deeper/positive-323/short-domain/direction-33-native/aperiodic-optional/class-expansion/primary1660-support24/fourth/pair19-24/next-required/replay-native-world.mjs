// Recompute physical memberships and replay every positive terminal, without a search.
import assert from 'node:assert/strict';
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import { extendPhysical, makeEnvironment, ops, prepareRoot, sha, verifyMarkedLeaf }
  from '../../../verify.mjs';

const here = new URL('./', import.meta.url);
const pairs = new URL('../', here);
const lane = new URL('../../../', here);
const bare = new URL('../../../../../', lane);
const read = (parent, name) => JSON.parse(readFileSync(new URL(name,parent),'utf8'));
const world = Number(process.argv[2]);
assert.ok(Number.isInteger(world) && world >= 0 && world < 291,'give one original world index');
const top = read(pairs,'plane-world-'+world+'.json');
const initial = read(here,'world-'+world+'.json');
const deeperPath = new URL('world-'+world+'-physical.json',here);
const additional = existsSync(deeperPath) ? JSON.parse(readFileSync(deeperPath,'utf8')).results : [];
const baseline = Array.from({length:13},(_,i)=>read(pairs,'direct-'+String(i*100).padStart(4,'0')+'.json'))
  .flatMap(block=>block.records).filter(r=>r.world===world&&r.record.status==='no_direct_contradiction');
assert.deepEqual(top.results.map(q=>q.keys),baseline.map(q=>q.keys));
assert.deepEqual(initial.cases.map(q=>q.keys[1]).sort(),[...top.open].sort());
const keySet = new Set(top.results.flatMap(r=>r.keys));
for (const c of initial.cases) for (const t of c.candidate_tables) keySet.add(c.mandated+':'+t.id);
const temporary=mkdtempSync(join(tmpdir(),'w102-signed33-bank-'));
try {
  if (!process.env.W102_NATIVE_59984) {
    const origin=new URL('template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/',bare);
    const bank=join(temporary,'rows.bin');
    execFileSync('python3',[fileURLToPath(new URL('decode-native-59984.py',origin)),
      fileURLToPath(new URL('native-59984-physical.json',origin)),bank]);
    process.env.W102_NATIVE_59984=bank;
  }
  const {g,flags,bank,primary,negative}=prepareRoot([...keySet].map(k=>k.split(':').map(Number)));
  assert.equal(sha(flags),'794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954');
  const marks=[read(lane,'complete.json').signed_inference.representatives,
    read(lane,'third/first-26-complete.json').additional_orbits,
    read(lane,'third/signed-after-26-638208.json').further_absolute,
    read(lane,'bare-forest/conditional-d33-18.json').consequences.map(r=>r.remaining),
    read(lane,'bare-forest/conditional-native-binaries.json').new_orbits.map(r=>r.forbidden)];
  for (const rows of marks) for (const [d,t] of rows) {
    for (const a of new Set([d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]])) {
      const i=a*g.N+t; negative[i>>3]|=1<<(i&7);
    }
  }
  assert.equal(sha(negative),'fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c');
  const table=new Map(bank.map(r=>[r.support+':'+r.id,r.cells]));
  assert.deepEqual(table.get('7:1351'),[...primary].sort((a,b)=>a[0]-b[0]));
  const second=table.get(top.results[0].keys[2]);
  const state=extendPhysical(g,flags,[primary,second],ops);
  assert.deepEqual(state.certificate,top.original19);
  assert.ok(state.flags);
  let terminals=0,joins=0,forced=0;
  function verify(row, extended, extra) {
    assert.deepEqual(extended.certificate,row.physical);
    if (!extended.flags) { terminals++; return false; }
    if (row.intersection.status==='bounded') return true;
    assert.equal(row.intersection.status,'excluded');
    const env=makeEnvironment(g,extended.flags,primary,second,extra,negative);
    const proof=verifyMarkedLeaf(env,row.intersection);
    assert.deepEqual(proof,row.replay);
    terminals++; joins+=proof.joins; forced+=proof.extra_inferred_lines;
    return false;
  }
  const kept=[];
  for (const row of top.results) {
    assert.equal(row.keys[0],'7:1351');
    assert.deepEqual(table.get(row.keys[2]),second);
    const third=table.get(row.keys[1]);
    const pair=extendPhysical(g,state.flags,[primary,second,third],ops);
    if (!verify(row,pair,[third])) continue;
    kept.push(row.keys[1]);
    const c=initial.cases.find(o=>o.keys[1]===row.keys[1]);
    for (const t of c.candidate_tables) assert.deepEqual(table.get(c.mandated+':'+t.id),t.cells);
    const expected=c.direct.filter(v=>v.record.status==='no_direct_contradiction').map(v=>v.keys);
    const groups=additional.filter(z=>z.keys.join('/')===row.keys.join('/'));
    if (!expected.length) { assert.equal(groups.length,0); continue; }
    assert.equal(groups.length,1,'deeper physical evidence not yet present');
    const group=groups[0];
    assert.deepEqual(group.checked.map(x=>x.keys),expected);
    const still=[];
    for (const candidate of group.checked) {
      const fourth=table.get(candidate.keys.at(-1));
      const next=extendPhysical(g,pair.flags,[primary,second,third,fourth],ops);
      if (verify(candidate,next,[third,fourth])) still.push(candidate.keys.at(-1));
    }
    assert.deepEqual(still,group.open);
  }
  assert.deepEqual(kept,top.open);
  console.log(JSON.stringify({world,signed_native_tables:keySet.size,original_pairs:baseline.length,
    replayed_terminals:terminals,subsequent_joins:joins,inferred_lines:forced,
    deeper_open:additional.flatMap(p=>p.open.map(k=>[...p.keys,k]))}));
} finally { rmSync(temporary,{recursive:true,force:true}); }
