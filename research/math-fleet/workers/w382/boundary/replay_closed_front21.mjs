/** Rebuild every nonempty twelve-bit class closed by the original 256 projections. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {projectedDownset} from './crossing_split_domain.mjs';

const input = file => JSON.parse(readFileSync(new URL(file,import.meta.url)));
const seeds = input('./pruned-projections.json')['21'];
const closed = projectedDownset(seeds);
const ban = numericTriple();
const count = new Uint32Array(4096), covered = new Uint32Array(4096);
physicalWords(21, word => {
  const k = word % 4096;
  count[k]++;
  if (closed[4194303 ^ ban(word)]) covered[k]++;
});
const classes = new Map();
for(let key=0;key<4096;key++) {
  if(count[key]>0 && count[key]===covered[key]) classes.set(key,{key,count:count[key],words:[]});
}
physicalWords(21,word => {
  const row=classes.get(word % 4096);
  if(!row) return;
  const allowed=4194303 ^ ban(word);
  const seed=seeds.find(r=>(allowed&r.early)===allowed);
  assert.ok(seed);
  row.words.push([word,seed.early]);
});
const expected=[...classes.values()];
assert.equal(expected.length,66);
assert.equal(expected.reduce((sum,r)=>sum+r.words.length,0),211);
assert.deepEqual(expected,input('./closed-front21.json'));
console.log(JSON.stringify({population:21,physical:count.reduce((a,b)=>a+b),closed_classes:66,closed_words:211}));
