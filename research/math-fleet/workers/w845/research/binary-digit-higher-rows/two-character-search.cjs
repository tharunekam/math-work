'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {solveFamily, verifyRows} = require('./character-families.cjs');

function runShard(shard, horizon = 140) {
  assert.ok(Number.isInteger(shard) && shard >= 0 && shard < 4);
  const rows = [];
  for (let code = 4 * shard; code < 4 * (shard + 1); code++) {
    const anchor = [1, ...Array.from({length: 4}, (_, j) => code & (1 << j) ? 1 : -1)];
    const result = solveFamily([4,5,6,7,8,9], horizon, Infinity, anchor);
    assert.ok(result.exhausted);
    if (result.maximum >= anchor.length) {
      verifyRows(result);
      assert.equal(result.witness[0].slice(0,5), anchor.map(x => x === 1 ? '+' : '-').join(''));
    }
    rows.push({code, anchor, ...result});
  }
  return rows;
}

function reconcile(shards, horizon) {
  const rows = shards.flat();
  assert.deepEqual(rows.map(r=>r.code).sort((a,b)=>a-b), Array.from({length:16},(_,i)=>i));
  const sums = Array(horizon + 1).fill(0n);
  for (const r of rows) {
    assert.ok(r.exhausted && r.horizon === horizon && r.anchor.length === 5);
    assert.deepEqual(r.anchor,[1,...Array.from({length:4},(_,j)=>r.code&(1<<j)?1:-1)]);
    if (r.maximum >= 5) verifyRows(r);
    for (let n=5; n<r.counts.length && n<=horizon; n++) sums[n]+=2n*BigInt(r.counts[n]);
  }
  const small = solveFamily([4,5,6,7,8,9], 5);
  for (let n=0;n<5;n++) sums[n]=BigInt(small.counts[n]);
  assert.equal(sums[5],BigInt(small.counts[5]));
  const maximum = Math.max(...rows.map(r => r.maximum));
  assert.ok(sums[maximum]>0n);
  if(maximum<horizon) assert.equal(sums[maximum+1],0n);
  return {horizon, maximum, fullFamilyObstructed:maximum<horizon, counts:sums.slice(0,Math.min(horizon+1,maximum+2)).map(String),
    unrestricted:[1,4,5,6,7,8,9], digitCharacters:[2,3], shiftedWitnessDegree:maximum+9,
    maximumWitness:rows.find(r=>r.maximum===maximum).witness};
}

module.exports = {runShard,reconcile};
if (require.main === module) {
  const mode = process.argv[2], dest = process.argv[3], horizon = Number(process.argv[4] || 140);
  if (mode === 'join') {
    const groups=Array.from({length:4},(_,i)=>JSON.parse(fs.readFileSync(path.join(dest,'part-'+i+'.json'),'utf8')));
    console.log(JSON.stringify(reconcile(groups,horizon),null,2));
  } else {
    const group=Number(mode);
    fs.mkdirSync(dest,{recursive:true});
    fs.writeFileSync(path.join(dest,'part-'+group+'.json'),JSON.stringify(runShard(group,horizon))+'\n');
  }
}
