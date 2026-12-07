/** Reproduce the population-41 exclusion with fourteen fixed outer sites. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {outerMasks, enumerateBand} from './bands.mjs';
import {opposite, isFree} from './search.mjs';

const tails=outerMasks(14);
const result=JSON.parse(readFileSync(new URL('all-right-sizes.json',import.meta.url),'utf8'));
assert.equal(outerMasks(15).length,0);
const noTen=enumerateBand(tails,10);
assert.ok(noTen.byTail.every(row=>row.count===0));
for (const expected of result.groups) {
  const k=expected.k, goal=27-k;
  const actual={k,goal,words:0,nodes:0,worst:0,positive:0};
  enumerateBand(tails,k,(near,tail)=>{
    const check=opposite(near+2**22*tail,goal);
    actual.words++;
    actual.nodes+=check.nodes;
    actual.worst=Math.max(actual.worst,check.nodes);
    if (check.word!==null) actual.positive++;
  });
  assert.deepEqual(actual,expected);
  assert.equal(actual.positive,0);
  console.log(JSON.stringify(actual));
}

const saturated=JSON.parse(readFileSync(new URL('../../finset-package/four-capacities/saturated-masks.json',import.meta.url),'utf8'));
const expected=JSON.parse(readFileSync(new URL('saturated-small.json',import.meta.url),'utf8'));
for(const row of expected){
  let words=0,free=0;
  enumerateBand(tails,row.k,(near,tail)=>{
    words++;
    const right=BigInt(near+tail*2**22);
    for(const mask of saturated.witnesses)if(isFree(BigInt(mask.word)|(right<<45n),90))free++;
  });
  assert.equal(words,row.rightWords);
  assert.equal(free,row.free);
  if(row.k===3)assert.equal(free,0);
}
