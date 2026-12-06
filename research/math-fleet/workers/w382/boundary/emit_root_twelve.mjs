/** Rebuild the selected subsequence from the original dense half census. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {allowedSuffix} from './root_scores.mjs';

const population=Number(process.argv[2]);
assert([21,22].includes(population));
const manifest=JSON.parse(readFileSync(new URL('matrix/root-twelve.json',import.meta.url)))[population];
const output=Buffer.alloc(8*manifest.selected);
const cap=new Uint8Array(4096);
for(let w=0;w<cap.length;w++){
  const valid=![1,2,3].some(d=>w & (w>>>d) & (w>>>(2*d)) & (w>>>(3*d)));
  if(valid)cap[w]=w.toString(2).replaceAll('0','').length;
}
for(let j=0;j<12;j++)for(let w=0;w<cap.length;w++){
  if(w & (1<<j))cap[w]=Math.max(cap[w],cap[w^(1<<j)]);
}
let visited=0,selected=0;
physicalWords(population,w=>{
  visited++;
  let left=2**23-1+2**23*allowedSuffix(w),upper=0;
  while(left){upper+=cap[left%4096];left=Math.floor(left/4096);}
  if(upper+population<=40){
    output.writeBigUInt64LE(BigInt(w),8*selected);
    selected++;
  }
});
assert.equal(visited,manifest.physical_size);
assert.equal(selected,manifest.selected);
assert.equal(createHash('sha256').update(output).digest('hex'),manifest.sorted_u64le_sha256);
writeFileSync(process.argv[3],output);
console.log(JSON.stringify({visited,selected,sha256:manifest.sorted_u64le_sha256}));
