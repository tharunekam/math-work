import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {maskCapacities, boundedCensus} from '../census/catalogue_search.mjs';
import {boundaryPrefixMax,numericTriple,projectionSummary} from './prefix_maxima.mjs';

const read = path=>JSON.parse(readFileSync(new URL(path,import.meta.url)));
const expected=read('whole21-forward.json'),ref=read('prefix-maxima.json');
const caps=read('../census/maxima-through-45.json').caps,table=maskCapacities(20);
const maxima=new Uint8Array(2**22);
for(let first=0;first<maxima.length;first+=65536){
  maxima.set(boundaryPrefixMax({start:first,stop:first+65536},table).maxima,first);
}
assert.equal(createHash('sha256').update(maxima).digest('hex'),ref.maxima_digest);
const {bits}=projectionSummary(maxima),hash=createHash('sha256'),buf=Buffer.alloc(8);
const ban=numericTriple(),counts=[0,0,0,0],origin=[0,0,0,0],strata=Array.from({length:64},()=>[0,0,0,0,0]);
const profile=boundedCensus(45,21,caps,4,w=>{
  buf.writeBigUInt64LE(BigInt(w));hash.update(buf);
  const available=(2**22-1)^ban(w),key=w%64;
  strata[key][0]++;
  for(let k=0;k<4;k++)if(bits[k][available]){counts[k]++;strata[key][k+1]++;if(w%2)origin[k]++;}
},{width:20,offsets:[0,5,10,15],table});
const result={profile,universe_sha256:hash.digest('hex'),right_populations:[19,20,21,22],
  left21_with_compatible_early:counts,left21_containing_origin_with_compatible_early:origin,
  low_six_classes:strata};
assert.deepEqual(result,expected);
console.log(JSON.stringify(result));
