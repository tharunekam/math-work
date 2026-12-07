import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {validParities} from './parities.mjs';
import {indexedParityCensus} from './indexed.mjs';
import {parityMatchings} from './matchings.mjs';
import {replayMatchings} from './replay-matchings.mjs';
import {compactParity} from './pack.mjs';
import {decodeParity} from './decode.mjs';
import {replayLeftPlans} from './check-left.mjs';
import {rightPrograms} from './right.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const sha=s=>createHash('sha256').update(s).digest('hex');
const manifest=JSON.parse(read('manifest.json'));
const parity=validParities(), byColumns=indexedParityCensus(parity);
const original=parityMatchings(parity), packed=compactParity(original);
assert.equal(packed.data,read('matching-data.txt').trimEnd());
assert.equal(sha(packed.data),manifest.matching_stream_sha256);
assert.deepEqual(packed.families,manifest.families);
const recovered=decodeParity(packed);
for(let i=0;i<recovered.length;i++)assert.deepEqual(recovered[i].rows,original[i].rows);
const matched=replayMatchings(recovered,true);
assert.deepEqual(matched.all,byColumns.all);
assert.deepEqual(matched.reports,manifest.matching_replay);
assert.deepEqual(byColumns.stats,manifest.indexed_replay);
assert.deepEqual(byColumns.stats.map(x=>x.accepted),[1466,432,22,866,106]);
for(const corrupt of [
  {...packed,bits:packed.bits-1},
  {...packed,data:'!'+packed.data.slice(1)},
  {...packed,data:packed.data.slice(0,-1)},
  {...packed,families:packed.families.map((f,i)=>i?f:{...f,rows:f.rows+1})}
])assert.throws(()=>decodeParity(corrupt));
assert.equal(sha(JSON.stringify(matched.all)),manifest.sorted_boards_sha256);
const small=JSON.parse(read('even14.json'));
assert.deepEqual(replayLeftPlans(small.left.plans,0,14,small.words),small.left.replay);
assert.deepEqual(rightPrograms(small.words),small.right);
const source=read('EvenFourteen.lean');
assert.equal(sha(source),manifest.lean_sha256);
for(const [fixed,code] of small.left.plans)assert(source.includes('⟨'+fixed+', '+code+'⟩'));
for(const row of small.right)assert(source.includes('evaluate 90 '+row.word+" 18 (List.range' 45 45) (fun _ => false) "+row.program+' = true'));
console.log(JSON.stringify({fixed:recovered.reduce((n,g)=>n+g.rows.length,0),pairs:manifest.opposite_pairs,
  words:matched.all.length,conditional_words:small.words.length,packed_bits:packed.bits,source:manifest.lean_sha256}));
