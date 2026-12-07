import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {outerMasks, enumerateBand} from './bands.mjs';
import {decodePopulation} from '../portable21/cores/decode.mjs';
import {crossingMask} from '../portable21/cutoffs/cutoff.mjs';

const fromHere = path => readFileSync(new URL(path, import.meta.url));
const manifest = JSON.parse(fromHere('../../census/population21/manifest.json'));
const chunks = manifest.chunks.map(meta => {
  const bytes=fromHere('../../census/population21/'+meta.name);
  assert.equal(createHash('sha256').update(bytes).digest('hex'),meta.sha256);
  return bytes;
});
const {low,high}=decodePopulation(manifest,chunks);
const tables = {};
for (const k of [6,7]) {
  const map=new Map();
  enumerateBand(outerMasks(20-k),k,(near,tail)=>{
    if (!map.has(near)) map.set(near,[]);
    map.get(near).push(tail);
  });
  tables[k]=map;
}
const stats=Array.from({length:8},()=>({left:0,rightOnlyViable:0,candidatePairs:0,physicalPairs:0}));
for (let i=0; i<low.length; i++) {
  const near=4194303^crossingMask(low[i],high[i]);
  let size=0;
  for (let a=near; a; a&=a-1) size++;
  if (size>7) continue;
  const row=stats[size];
  row.left++;
  if (size<6) continue;
  const left=BigInt(low[i]) | (BigInt(high[i])<<32n);
  let pairs=0;
  function test(sub,k) {
    for (const tail of tables[k].get(sub)??[]) {
      pairs++;
      const board=left | (BigInt(sub)<<45n) | (BigInt(tail)<<67n);
      let hasAP=false;
      for (let d=1n; d<30n; d++) {
        if (board & (board>>d) & (board>>(2n*d)) & (board>>(3n*d))) {hasAP=true; break;}
      }
      if (!hasAP) row.physicalPairs++;
    }
  }
  test(near,size);
  if (size===7) for (let x=near;x;x&=x-1) test(near^(x&-x),6);
  if (pairs) row.rightOnlyViable++;
  row.candidatePairs+=pairs;
}
assert.deepEqual(stats,JSON.parse(fromHere('sparse-projection.json')).byAvailableSites);
console.log(JSON.stringify(stats));
