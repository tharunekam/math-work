import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {joinedLoops,verifyLoops} from './joined-strip-loops.mjs';
import {makeSignalCase} from './make-strip-signal.mjs';

const read=name=>readFile(new URL(name,import.meta.url),'utf8');
const data=JSON.parse(await read('./joined-strip-loops.json'));
let checks=0;
for(const trace of data.traces) {
  const p=trace.center.length;
  assert.equal(trace.center[trace.at%p],'0');
  assert.equal(trace.length%p,0);
  const generated=joinedLoops(trace,trace.at,trace.length/p);
  assert.deepEqual(generated,trace);
  verifyLoops(trace);
  const filename='../../candidate/seven-history/W51Signal'+p+'.lean';
  assert.equal(makeSignalCase(trace),await read(filename));
  checks+=2*trace.width*trace.length;
  // Probe every four-block selection with an independent row-update loop.
  for(let signal=0;signal<data.four_block_binary_words;signal++) {
    let row=trace.initial;
    for(let t=0;t<4*trace.length;t++) {
      const j=t%trace.length, block=Math.floor(t/trace.length), bit=(signal>>block)&1;
      if(j===0)assert.equal(row,trace.initial);
      if(j===trace.at)assert.equal(row&1,bit);
      const old=Array.from({length:trace.width},(_,k)=>(row>>k)&1);
      const left=Number(trace.center[t%p]), right=Number(trace.exterior[bit][j]);
      const band=[left,...old,right];
      row=old.reduce((sum,_,k)=>sum+
        (band[k]^(band[k+1]|band[k+2]))*2**k,0);
    }
    assert.equal(row,trace.initial);
  }
}
assert.equal(checks,data.individual_cell_updates);
console.log(JSON.stringify({paired_updates:checks,block_choices:data.four_block_binary_words,
  mixed_updates:checks/2*4*data.four_block_binary_words}));
