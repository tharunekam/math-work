/** Independently verify the prefix classification using literal progressions in original coordinates. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {boundaryTariffs} from './masked_partition_prices.mjs';
import {projectedDownset} from './crossing_split_domain.mjs';

function literalPrefixCheck(pop,closed,physical,ban) {
  const crossings=[];
  for(let d=22;d>0;d--) for(let a=66-3*d;a>=0;a--) {
    const points=[a,a+d,a+2*d,a+3*d];
    let low=0,high=0,right=0,n=0;
    for(const j of points) {
      if(j<32)low|=1<<j;
      else if(j<45)high|=1<<(j-32);
      else{right|=1<<(j-45);n++;}
    }
    if(n>=2)crossings.push([low,high,right,n]);
  }
  crossings.sort((a,b)=>a[3]-b[3]);
  const bins=[0,0,0], byDemand=Array(23).fill(0),varied=[];
  let nodes=0,largest=0;
  physical(pop,left=>{
    const available=4194303^ban(left),lo=left|0,hi=Math.floor(left/2**32);
    if(closed[available]){bins[0]++;return;}
    const edges=[];
    for(const [l,h,r] of crossings)if((lo&l)===l&&(hi&h)===h&&(available&r)===r)edges.push(r);
    const solved=new Set();
    function walk(a){
      nodes++;
      if(closed[a]||solved.has(a))return -1;
      let edge=0;
      for(const e of edges)if((a&e)===e){edge=e;break;}
      if(!edge)return a;
      while(edge){
        const bit=2**(31-Math.clz32(edge));
        const result=walk(a-bit);if(result!==-1)return result;
        edge-=bit;
      }
      solved.add(a);
      return -1;
    }
    const before=nodes,end=walk(available);
    largest=Math.max(largest,nodes-before);
    if(end<0){bins[1]++;return;}
    bins[2]++;
    if((end&available)!==end||closed[end]||edges.some(e=>(end&e)===e))throw Error('uncertified terminal');
    const board=BigInt(left)|(BigInt(end)<<45n);
    for(let d=1n;3n*d<67n;d++)if(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)))throw Error('physical progression at surviving terminal');
    let minimal=end;
    for(let j=21;j>=0;j--)if((minimal&(1<<j))&&!closed[minimal^(1<<j)])minimal^=1<<j;
    let units=0;for(let e=minimal;e;e&=e-1){if(!closed[minimal^(e&-e)])throw Error('nonminimal support');units++;}
    byDemand[units]++;
    if(varied.length<8&&!varied.some(r=>r[1]===minimal))varied.push([left,minimal]);
  });
  return {population:pop,outcomes:bins,raw_nodes:nodes,largest,terminal_minimal_sizes:byDemand,examples:varied};
}

const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)));
const costs=boundaryTariffs(exactCap23().subarray(0,2**20),read('../census/maxima-through-45.json').caps).prices;
const templates=read('pruned-projections.json');
const first=read('matrix/central-compatibility/complete-prefix-cuts.json');
const second=read('matrix/central-compatibility/prefix-cuts-independent.json');
for (const pop of [22,21]) {
  const flags=projectedDownset(templates[pop]);
  for(let j=0;j<flags.length;j++) flags[j]|=costs[j]<=40-pop;
  const result=literalPrefixCheck(pop,flags,physicalWords,numericTriple());
  assert.deepEqual(result,second.results.find(r=>r.population===pop));
  const primary=first.population_records.find(r=>r.population===pop);
  assert.deepEqual(result.outcomes,[primary.base,primary.further_closed,primary.open]);
  console.log(JSON.stringify(result));
}
