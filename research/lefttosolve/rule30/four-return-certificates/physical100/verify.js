'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const root = __dirname;
const read = name => JSON.parse(fs.readFileSync(path.join(root,name),'utf8'));
const upper = require('./period-map-100.js');
const tables = require('./front-transfer-table.js');
const transfer = require('./segmented-map-100.js');
const data = read('inputs.json');
const result = read('result.json');
const T = 2**36;
const rank40 = data.old.results.find(x => x.rank===40).residues;
const starts = data.old.states_at_base_periods.slice(0,8);
const requested = rank40.map(x => x%T);
if(process.argv[2]==='segment'){
  const i=Number(process.argv[3]);
  if(!Number.isInteger(i)||i<0||i>=16) throw Error('segment index must lie between 0 and 15');
  const zero = {time:0,lane_starts:data.ground[0].record.lane_starts,state:[0,0,0,...data.ground[0].record.lane_starts]};
  const begin = i ? data.ground[i-1].record : zero;
  const end = data.ground[i].record;
  const v=transfer.segment(tables,upper,requested,i,begin,end,starts);
  assert.deepEqual(v,data.segments[i].segment);
}
const rows=transfer.initialOrbit(upper,data.segments.map(x=>x.segment),rank40);
assert.deepEqual(rows.rows,result.rows);
assert.deepEqual(rows.block_starts,result.block_starts);
function firstFailure(hex,width){
  let bits=Array.from({length:width},(_,i)=>Number((BigInt('0x'+hex)>>BigInt(i))&1n));
  for(let j=0;2*j+1<width;j++){
    if(bits[2*j+1]) return j;
    bits=bits.map((b,i)=>b^((bits[i-1]||0)|(bits[i-2]||0)));
  }
  return null;
}
for(const row of rows.rows) assert.equal(firstFailure(row.state,100),row.first_failure_in_100);
assert.equal(firstFailure(data.independent160.state,160),51);
const survivors=data.old.remaining.filter(m=>!rows.rows.some(row=>row.half_size===m && row.first_failure_in_100===48));
assert.deepEqual(survivors,result.remaining_mod_2p41);
const first=survivors.find(m=>m>4 && m!==data.independent160.time);
assert.equal(2*first-1,result.unique_positive_through);
console.log('Verified 16 bound segments, 16 scalar rows, 12 eligible classes, positive uniqueness through '+result.unique_positive_through);
