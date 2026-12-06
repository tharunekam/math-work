'use strict';

const assert=require('node:assert/strict');
const crypto=require('node:crypto');
const {scanSmall}=require('../../small-exceptional-orders/verify-small-primary.cjs');
const {independentSmall}=require('../../small-exceptional-orders/verify-small-independent.cjs');
const base=require('../../small-exceptional-orders/small-order-check.json');
const data=require('./hundred-million-check.json');

function verify(){
  for(const [name,which] of [['primary','p'],['independent','i']]){
    let first=data.ordinary_low_exclusive+1;
    let state=base.orders['3'][name+'_batches'].at(-1).state;
    let orders=0,heads=0,nodes=0,depth=0;
    for(const shard of data.shards[name]){
      assert.equal(first,shard.first);
      const bytes=Buffer.from(JSON.stringify({n:5,which,rows:shard.rows})+'\n','utf8');
      assert.equal(bytes.length,shard.size);
      assert.equal(crypto.createHash('sha256').update(bytes).digest('hex'),shard.sha256);
      assert.equal(crypto.createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex'),shard.sha);
      for(const row of shard.rows){
        assert.equal(row.start,first);
        const got=name==='primary'?scanSmall(first,row.end,state,5,52):independentSmall(first,row.end,state,5,52);
        delete got.rows;
        assert.deepEqual({...got,start:first,end:row.end},row);
        assert.equal((got.remaining||got.unresolved).length,0);
        orders+=got.eligible??got.orders;heads+=got.candidates??got.tests;
        nodes+=got.nodes??got.visited;depth=Math.max(depth,got.last??got.maxDepth);
        first=row.end+1;state=got.state;
      }
      assert.equal(first,shard.last+1);
    }
    assert.equal(first,data.ordinary_high_inclusive+1);
    for(const [k,v]of Object.entries({orders,heads,nodes,depth}))assert.equal(data.summary[name][k],v);
  }
  const k=100000005n;
  assert.equal((k*(k+1n)/2n+5n)/4n,BigInt(data.maximum_exceptional_exponent_unbounded_ordinary));
  return data.summary;
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
