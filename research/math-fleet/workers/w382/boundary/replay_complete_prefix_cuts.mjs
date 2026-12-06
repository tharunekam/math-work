/** Exhaust all original four-term progressions in the first 67 places against both dense half populations. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {boundaryTariffs} from './masked_partition_prices.mjs';
import {projectedDownset} from './crossing_split_domain.mjs';

function minimalUncovered(closed) {
  const minima=[];
  for(let w=0;w<closed.length;w++){
    if(closed[w])continue;
    let minimal=true;
    for(let bits=w;bits;bits&=bits-1)if(!closed[w^(bits&-bits)]){minimal=false;break;}
    if(!minimal)continue;
    let free=true;for(let d=1;3*d<22;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){free=false;break;}
    minima.push([w,free]);
  }
  return minima;
}

function completePrefixCuts(pop,closed,physical,ban) {
  const full=2**22-1, singles=new Uint32Array(22),pairs=new Uint32Array(22);
  const near=Array.from({length:22},(_,d)=>2**(45-d));
  const far=Array.from({length:22},(_,d)=>2**(45-2*d));
  const early=Array.from({length:22},(_,d)=>2**d-1);
  let seen=0,initial=0,blocked=0,maxNodes=0,nodes=0,tests=0;
  const reasons=Array(6).fill(0),samples={proved:[],open:[]},memo=new Map();
  function visit(available) {
    nodes++;
    if(closed[available]){reasons[0]++;return -1;}
    if(memo.has(available)){reasons[1]++;return memo.get(available);}
    let hit=0,kind=0;
    for (let d=1;d<=21&&!hit;d++) {
      const possible=available & (available>>>d) & pairs[d];
      if(possible){const b=possible&-possible;hit=b|(b<<d);kind=2;}
    }
    for (let d=1;d<=10&&!hit;d++) {
      const possible=available & (available>>>d) & (available>>>(2*d)) & singles[d];
      if(possible){const b=possible&-possible;hit=b|(b<<d)|(b<<(2*d));kind=3;}
    }
    for (let d=1;d<=7&&!hit;d++) {
      const possible=available & (available>>>d) & (available>>>(2*d)) & (available>>>(3*d));
      if(possible){const b=possible&-possible;hit=b|(b<<d)|(b<<(2*d))|(b<<(3*d));kind=4;}
    }
    if(!hit){reasons[5]++;return available;}
    reasons[kind]++;
    for(let bits=hit;bits;bits&=bits-1) {
      const found=visit(available^(bits&-bits));
      if(found>=0){memo.set(available,found);return found;}
    }
    memo.set(available,-1);
    return -1;
  }
  physical(pop,w=>{
    seen++;
    const available=full^ban(w);
    if(closed[available]){initial++;return;}
    memo.clear();
    for(let d=1;d<=21;d++){
      singles[d]=Math.floor(w/near[d])&early[d];
      pairs[d]=singles[d]&Math.floor(w/far[d]);
    }
    const before=nodes,found=visit(available),cost=nodes-before;
    maxNodes=Math.max(maxNodes,cost);
    if(found<0){
      blocked++;
      if(cost>8&&samples.proved.length<8)samples.proved.push([w,available,cost]);
    } else {
      tests++;
      if(samples.open.length<8){
        if((available&found)!==found||closed[found])throw Error('invalid survivor');
        const board=BigInt(w)|(BigInt(found)<<45n);
        for(let d=1n;3n*d<67n;d++)if(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)))throw Error('invalid original geometry');
        samples.open.push([w,available,found,cost]);
      }
    }
  });
  if(initial+blocked+tests!==seen)throw Error('incomplete physical population');
  return {population:pop,physical:initial+blocked+tests,base:initial,further_closed:blocked,
          open:tests,nodes,largest_tree:maxNodes,reasons,samples};
}
const read = file => JSON.parse(readFileSync(new URL(file,import.meta.url)));
const record=read('matrix/central-compatibility/complete-prefix-cuts.json');
const seed=read('pruned-projections.json'),ranks=read('../census/maxima-through-45.json').caps;
const price=boundaryTariffs(exactCap23().subarray(0,2**20),ranks).prices,ban=numericTriple();
for (const pop of [22,21]) {
  const flags=projectedDownset(seed[pop]);
  for(let w=0;w<flags.length;w++)flags[w]|=price[w]<=40-pop;
  const small=minimalUncovered(flags),hist={};
  for(const [w,legal] of small){
    const size=w.toString(2).replaceAll('0','').length;
    (hist[size]??=[0,0])[Number(legal)]++;
  }
  assert.deepEqual({count:small.length,size_histogram_illegal_then_legal:hist},record.minimal_uncovered_masks[pop]);
  const result=completePrefixCuts(pop,flags,physicalWords,ban);
  assert.deepEqual(result,record.population_records.find(r=>r.population===pop));
  console.log(JSON.stringify(result));
}
