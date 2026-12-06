'use strict';

const assert=require('node:assert/strict');
const original=require('../small-order-check.json');
const {scanSmall}=require('../verify-small-primary.cjs');
const {independentSmall}=require('../verify-small-independent.cjs');
const result=require('./hundred-million-check.json');

function verify(n,lane) {
  const primary=lane==='primary', old=original.orders[n][lane+'_batches'];
  let start=13_333_336, state=old.at(-1).state;
  const first={eligible:0,heads:0,nodes:0,maximumDepth:0};
  for(let sequence=1;sequence<=4;sequence++) {
    const shard=require('./n'+n+'-'+lane+'-'+sequence+'.json');
    assert.equal(shard.n,n);
    assert.equal(shard.which, primary?'p':'i');
    for (const row of shard.rows) {
      assert.equal(row.start,start);
      const got=primary?scanSmall(start,row.end,state,n,52):independentSmall(start,row.end,state,n,52);
      delete got.rows;
      assert.deepEqual({...got,start,end:row.end},row);
      assert.equal((got.remaining||got.unresolved).length,0);
      first.eligible+=primary?got.eligible:got.orders;
      first.heads+=primary?got.candidates:got.tests;
      first.nodes+=primary?got.nodes:got.visited;
      first.maximumDepth=Math.max(first.maximumDepth,primary?got.last:got.maxDepth);
      start=row.end+1;
      state=got.state;
    }
  }
  assert.equal(start,100_000_002);
  assert.deepEqual(first,result.summaries[n][lane]);
  return first;
}
module.exports={verify};
if(require.main===module)for(const n of [3,7])
  for(const lane of ['primary','independent'])console.log(n,lane,verify(n,lane));
