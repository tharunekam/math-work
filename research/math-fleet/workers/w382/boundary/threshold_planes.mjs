/** Check all 2^23 physical availability masks by two independent constructions. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';

const digest = bytes => createHash('sha256').update(bytes).digest('hex');
function makeThresholds(n) {
  const limit=2**n, length=Math.ceil(limit/32), kmax=n;
  const planes=Array.from({length:kmax+1},()=>new Uint32Array(length)), counts=Array(kmax+1).fill(0);
  for(let w=0;w<limit;w++){
    let legal=true;
    for(let d=1;3*d<n;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){legal=false;break;}
    if(!legal)continue;
    const k=popcount(w);counts[k]++;planes[k][w>>>5]|=1<<(w&31);
  }
  const seedCounts=counts.slice(),info=[];
  const masks=[0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff];
  for(let k=0;k<=n;k++){
    const t=planes[k]; const seed=digest(new Uint8Array(t.buffer));
    if(counts[k])for(let j=0;j<n;j++){
      const bit=1<<j;
      if(j<5){for(let q=0;q<length;q++)t[q]|=(t[q]&masks[j])<<bit;}
      else{const step=bit>>>5;for(let base=0;base<length;base+=2*step)for(let q=0;q<step;q++)t[base+step+q]|=t[base+q];}
    }
    let set=0;for(const q of t)set+=popcount(q);
    info.push({population:k,legal_seeds:seedCounts[k],supporting_masks:set,seed_sha256:seed,upward_sha256:digest(new Uint8Array(t.buffer))});
  }
  return {info,planes};
}
function checkAllRanks(planes,n,independent){
 const limit=2**n,highest=planes.findLastIndex(t=>t.some(v=>v!==0)),hist=Array(highest+1).fill(0),ranks=new Uint8Array(limit);
 for(let w=0;w<limit;w++){
   let lo=0,hi=highest+1;
   while(hi>lo+1){const mid=(lo+hi)>>>1;if((planes[mid][w>>>5]>>>(w&31))&1)lo=mid;else hi=mid;}
   ranks[w]=lo;hist[lo]++;
   if(lo!==independent[w])throw Error('mismatched exact capacity at '+w);
 }
 return {masks:limit,highest,histogram:hist,sha256:digest(ranks)};
}

export function checkOriginal() {
  assert.equal(new Uint8Array(new Uint16Array([1]).buffer)[0],1);
  const result=JSON.parse(readFileSync(new URL('threshold-23.json',import.meta.url)));
  const {planes,info}=makeThresholds(23);
  assert.deepEqual(result.planes,info);
  const report=checkAllRanks(planes,23,exactCap23());
  assert.deepEqual(result.independent,report);
  return report;
}
if(process.argv[1]===fileURLToPath(import.meta.url)) console.log(JSON.stringify(checkOriginal()));
