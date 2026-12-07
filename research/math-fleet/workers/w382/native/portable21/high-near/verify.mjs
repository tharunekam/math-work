import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {decodeFootprint} from '../footprint20/codec.mjs';
import {coverTen} from './cover.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const {yes}=decodeFootprint(Buffer.from(read('../footprint20/decision.b64'),'base64'));
const run=coverTen(yes), expected=JSON.parse(read('receipt.json')), chosen=JSON.parse(read('chosen.json'));
assert.deepEqual(run.chosen,chosen);assert.equal(run.rows,expected.freeTenMasks);
const positive=new Map(yes);
for(const {mask,word} of chosen){
  assert.equal(positive.get(mask),word);
  const w=BigInt(word);
  assert.equal(Number(w&4194303n),mask);assert.equal(w.toString(2).replaceAll('0','').length,20);
  for(let d=1n;3n*d<45n;d++)assert.equal(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)),0n);
}
console.log(JSON.stringify({freeTen:run.rows,selected:chosen.length}));
