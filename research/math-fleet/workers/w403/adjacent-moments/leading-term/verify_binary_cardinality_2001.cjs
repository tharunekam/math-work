'use strict';

const assert = require('node:assert/strict');
const {leading} = require('./fixed_cardinality_301.cjs');
const {independentLeading} = require('./independent_cardinality_leading.cjs');
const {replayLargePair} = require('./large_order_prefix.cjs');
const certificate = require('./binary-cardinality-2001.json');

function headsFor(ordinary,exceptional,difference,factorials) {
  const q=exceptional+2;
  let left=factorials[ordinary]<<BigInt(Math.max(0,difference+1));
  let right=factorials[q]<<BigInt(Math.max(0,-difference-1));
  let a=left,b=right;
  while(b) [a,b]=[b,a%b];
  left/=a; right/=a;
  return {[ordinary]:[left,left],[q]:[right,right]};
}

function verify() {
  const maximum=certificate.maximum_cardinality;
  assert.equal(maximum,2001);
  const primary=leading(maximum);
  assert.deepEqual(independentLeading(maximum),primary);
  assert.equal(primary.eligible,certificate.eligible_cardinality_pairs);
  assert.equal(primary.cases.length,certificate.rows.length);
  const pairs=new Set();
  const factorials=[1n];
  for(let i=1;i<=maximum+2;++i) factorials.push(BigInt(i)*factorials[i-1]);
  let nodes=0,peak=0,depth=0;
  for(const [i,parameters] of primary.cases.entries()) {
    const [s,t,minimum,difference]=parameters;
    const saved=certificate.rows[i];
    assert.deepEqual(saved.slice(0,4),parameters);
    const H=saved[4],heads=headsFor(s,t,difference,factorials);
    const actual=replayLargePair(s,t+2,Math.log2(minimum),heads,H);
    assert.equal(actual.remaining,0);
    const last=actual.stages.at(-1)[0];
    assert.deepEqual([actual.nodes,last,actual.maxWidth],saved.slice(5));
    pairs.add(s+','+t);
    nodes+=actual.nodes;peak=Math.max(peak,actual.maxWidth);depth=Math.max(depth,last);
  }
  assert.equal(pairs.size,certificate.surviving_cardinality_pairs);
  assert.equal(primary.cases.length,certificate.cases);
  assert.equal(nodes,certificate.prefix_nodes);
  assert.equal(peak,certificate.largest_frontier);
  assert.equal(depth,certificate.largest_exponent_examined);
  assert.equal(certificate.surviving_frontiers,0);
  return {cases:primary.cases.length,nodes,peak,depth};
}
module.exports={verify};
if(require.main===module) console.log(JSON.stringify(verify()));
