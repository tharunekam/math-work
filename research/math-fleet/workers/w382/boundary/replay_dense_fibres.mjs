/** Reconstruct a quarter of the high-density central classes and verify each reflected exclusion. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {makeCoreOracle} from './check_sparse_cores.mjs';
import {enumerate, reflect} from './replay_small_left_fibres.mjs';

const part = Number(process.argv[2]);
assert(Number.isInteger(part) && part >= 0 && part < 4);
const directory = new URL('matrix/central-compatibility/dense-fibres/', import.meta.url);
const packet = JSON.parse(readFileSync(new URL('part-'+part+'.json', directory)));
const plan = JSON.parse(readFileSync(new URL('matrix/anchored-partition/plan.json', import.meta.url)));
const keys = plan.count_at_key.map((profiles, key) => ({profiles,key})).filter(r =>
  r.profiles && r.key.toString(2).replaceAll('0','').length >= 7);
assert.equal(keys.length,256);
assert.deepEqual(packet.groups.map(r=>r.key), keys.slice(part*64,(part+1)*64).map(r=>r.key));
const cap = exactCap23().subarray(0, 2**20);
const reverseCheck = makeCoreOracle(cap,21);
const checked = new Map();
for (const group of packet.groups) {
  const actual = enumerate(group.key,20,cap);
  assert.equal(actual.nodes, group.enumeration_states);
  assert.deepEqual(actual.selections, group.left_words);
  for (const word of actual.selections) {
    if (checked.has(word)) continue;
    const board = BigInt(word)|(BigInt(group.key)<<45n);
    assert.equal(word.toString(2).replaceAll('0','').length,20);
    for (let d=1n;3n*d<90n;d++) assert.equal(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)),0n);
    const mirror = reflect(word);
    const result = reverseCheck(mirror);
    assert.equal(result.left,null);
    checked.set(word,[word,mirror,result.nodes]);
  }
}
assert.deepEqual([...checked.values()].sort((a,b)=>a[0]-b[0]),packet.right_exclusions);
const counts = new Uint32Array(4096);
physicalWords(21,w=>counts[w%4096]++);
for(const group of packet.groups) assert.equal(counts[group.key],group.physical_profiles);
console.log(JSON.stringify({part,classes:packet.groups.length,distinct_left:checked.size}));
