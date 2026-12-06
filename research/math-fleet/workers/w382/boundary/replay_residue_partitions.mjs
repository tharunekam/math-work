/** Compare uniform-stride decompositions with every optimal consecutive partition. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {boundaryTariffs} from './masked_partition_prices.mjs';

function residuePartitionPrices(small, ranks, maximumStep=12) {
  function rankOfResidual(length, variable, word) {
    const available = word+(2**(length-variable)-1)*2**variable;
    const cost=new Uint8Array(length+1);
    for(let end=1;end<=length;end++) {
      let best=length;
      for(let start=0;start<end;start++) {
        const size=end-start, sub=Math.floor(available/2**start)%(2**size);
        best=Math.min(best,cost[start]+(size<=20?small[sub]:ranks[size]));
      }
      cost[end]=best;
    }
    return cost[length];
  }
  const stages=[];
  for(let step=2;step<=maximumStep;step++) {
    const rows=[];
    for(let first=0;first<step;first++) {
      const length=1+Math.floor((44-first)/step), variable=1+Math.floor((21-first)/step);
      const firstHalf=new Uint16Array(2048), secondHalf=new Uint16Array(2048);
      for(let u=0;u<2048;u++) for(let j=0;j<variable;j++) {
        const site=first+j*step;
        (site<11?firstHalf:secondHalf)[u] |= ((u>>>(site%11))&1)<<j;
      }
      const table=Uint8Array.from({length:2**variable},(_,w)=>rankOfResidual(length,variable,w));
      rows.push({firstHalf,secondHalf,table});
    }
    stages.push(rows);
  }
  return stages;
}

const read = path => JSON.parse(readFileSync(new URL(path,import.meta.url)));
const wanted = read('matrix/central-compatibility/residue-partitions.json');
const ranks = read('../census/maxima-through-45.json').caps;
const small = exactCap23().subarray(0,2**20);
const consecutive = boundaryTariffs(small,ranks).prices;
const best = consecutive.slice();
const partitions = residuePartitionPrices(small,ranks);
const gained = {21:new Map(),22:new Map()};
for (let mask=0; mask<best.length; mask++) {
  for (const lines of partitions) {
    let total=0;
    for (const row of lines) {
      total += row.table[row.firstHalf[mask&2047]|row.secondHalf[mask>>>11]];
    }
    best[mask]=Math.min(best[mask],total);
  }
  for (const pop of [21,22]) {
    const threshold=40-pop;
    if (consecutive[mask]>threshold && best[mask]<=threshold) gained[pop].set(mask,0);
  }
}
assert.equal(createHash('sha256').update(best).digest('hex'),wanted.minimum_price_sha256);
assert.equal(gained[22].size,0);
const old=read('pruned-projections.json')[21], ban=numericTriple();
physicalWords(21,w=>{
  const mask=(2**22-1)^ban(w);
  if (gained[21].has(mask)) gained[21].set(mask,gained[21].get(mask)+1);
});
const rows=[...gained[21]].map(([available,profiles])=>({
  available,profiles,already_projected:old.some(r=>(r.early&available)===available)
}));
assert.deepEqual(rows,wanted.gained_masks);
assert.equal(rows.reduce((sum,r)=>sum+r.profiles,0),wanted.net_new_physical_over_consecutive[21]);
assert.equal(rows.reduce((sum,r)=>sum+(r.already_projected?0:r.profiles),0),
  wanted.net_new_physical_over_consecutive_and_512[21]);
console.log(JSON.stringify({patterns:best.length,extra_masks:rows.length,
  extra_physical:wanted.net_new_physical_over_consecutive_and_512}));
