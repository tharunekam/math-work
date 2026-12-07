/** Reproduce each finite endpoint exclusion with its exact prescribed number of points in either half. */
import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {maskCapacities, checkMaskCapacities} from '../../census/catalogue_search.mjs';
import {searchBoundary} from './boundary-kernel.mjs';

function pop(word) {
  let n = 0;
  while (word) { word &= word-1; n++; }
  return n;
}

function domain(demand, reflection) {
  const cases = [];
  for (let a = 0; a < 64; a++) {
    if (a & (a>>>1) & (a>>>2) & (a>>>3)) continue;
    for (let b = 0; b < 64; b++) {
      if (b & (b>>>1) & (b>>>2) & (b>>>3)) continue;
      if (reflection && b < a) continue;
      let allowed = true;
      for (let shift = 0; shift <= 6; shift++) {
        const first = a & ((1 << shift)-1);
        const last = b & ((1 << (6-shift))-1);
        if (pop(first) + pop(last) < demand) { allowed = false; break; }
      }
      if (allowed) cases.push([a,b]);
    }
  }
  return cases;
}

const [name, shardText, shardsText, path] = process.argv.slice(2);
const shard=Number(shardText), shards=Number(shardsText);
assert.ok(['balanced42','unequal42','unequal41'].includes(name) && path);
assert.ok(Number.isInteger(shards) && Number.isInteger(shard) && 0 <= shard && shard < shards);
const cases=domain(name==='unequal41'?3:4,name==='balanced42');
assert.equal(cases.length,{balanced42:63,unequal42:117,unequal41:797}[name]);
const cap = maskCapacities(20);
checkMaskCapacities(20,cap);
const rows=[];
const receipt={name,shard,shards,domain:cases.length,source:process.env.GITHUB_SHA,
               run:process.env.GITHUB_RUN_ID,completed:false,rows};
for (let index = shard; index < cases.length; index += shards) {
  const [a,b]=cases[index];
  const targets = name==='balanced42' ? [[21,21]] :
    name==='unequal42' ? [[24,18],[23,19],[22,20]] : [[21,20]];
  for (const [left,right] of targets) {
    const result = searchBoundary(cap,a,b,left,right,true);
    rows.push({index,...result});
    writeFileSync(path,JSON.stringify(receipt)+'\n');
    assert.ok(result.complete && result.found===null, 'A counterexample or unfinished search was recorded');
  }
}
if (name==='balanced42' && shards===1) {
  assert.equal(rows.reduce((s,r)=>s+r.nodes,0),410175209);
  assert.equal(rows.reduce((s,r)=>s+r.leftLeaves,0),372262);
}
receipt.completed=true;
writeFileSync(path,JSON.stringify(receipt)+'\n');
console.log(JSON.stringify({name,shard,shards,checked:rows.length,nodes:rows.reduce((s,r)=>s+r.nodes,0)}));
