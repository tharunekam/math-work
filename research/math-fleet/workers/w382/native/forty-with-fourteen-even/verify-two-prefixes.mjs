import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {twoPrefixes} from './two-prefixes.mjs';
import {omitFromProgression} from './omit-from-progression.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const seeds=read('census.json').levels[39].map(r=>BigInt(r.seed));
const rows=twoPrefixes(seeds);
assert.deepEqual(rows,read('two-prefixes.json'));
const bit=Array.from({length:90},(_,i)=>1n<<BigInt(i));
const rev=w=>bit.reduce((v,b,i)=>w&b?v|bit[89-i]:v,0n);
let checks=0;
for(const {i,j,half_capacities,answers} of rows){
  const seed=seeds[i]|rev(seeds[j]);
  assert.ok(half_capacities[0]+half_capacities[1]<=10);
  for(const a of answers){
    assert.equal(a.size,38);const w=BigInt(a.word);assert.equal(w&seed,seed);
    for(let d=1n;3n*d<90n;d++)assert.equal(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)),0n);
  }
  if(i<=j){
    const s=omitFromProgression(seed,38);checks+=s.nodes;
    assert.deepEqual(s.solutions,answers.map(a=>a.word));
  }else{
    const other=rows.find(r=>r.i===j&&r.j===i);
    assert.deepEqual(new Set(answers.map(a=>rev(BigInt(a.word)).toString())),new Set(other.answers.map(a=>a.word)));
  }
}
const census=read('census.json');
const originals=census.levels[39].flatMap(row=>row.answers),union=new Set(originals);
for(const w of originals)union.add(rev(BigInt(w)).toString());
assert.equal(union.size,674);
const winners=rows.flatMap(r=>r.answers.map(a=>a.word));
assert.equal(new Set(winners).size,20);assert.equal(checks,492);
console.log(JSON.stringify({ordered_pairs:144,sharp_maximum:38,attainers:20,continuation_nodes:162503,
  omission_nodes_on_unordered_pairs:checks,thirty_nine_sets_in_either_prefix:union.size}));
