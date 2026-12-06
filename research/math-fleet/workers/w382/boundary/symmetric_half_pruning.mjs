/** Iteratively remove oriented half words with no possible mate among the preceding survivors. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {resolve} from 'node:path';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';

export function symmetricCore(physical,ban,pop) {
  const size=2**22, full=size-1;
  const reverse=new Uint16Array(2048);
  for(let w=1;w<reverse.length;w++)reverse[w]=(reverse[w>>>1]>>>1)|((w&1)<<10);
  const inward=w=>{const hi=Math.floor(w/2**23);return (reverse[hi&2047]<<11)|reverse[hi>>>11];};
  const mass=new Uint32Array(size), history=[];
  let physicalCount=0;
  physical(pop,w=>{mass[inward(w)]++;physicalCount++;});
  function accumulate(){
    for(let bit=1;bit<size;bit*=2)for(let a=0;a<size;a+=2*bit)
      for(let j=a;j<a+bit;j++)mass[j+bit]+=mass[j];
  }
  accumulate();
  const words=new Float64Array(physicalCount),available=new Uint32Array(physicalCount),inside=new Uint32Array(physicalCount);
  let kept=0,total=0,largest=0;
  physical(pop,w=>{
    const a=full^ban(w),neighbors=mass[a];
    if(!neighbors)return;
    total+=neighbors;largest=Math.max(largest,neighbors);words[kept]=w;available[kept]=a;inside[kept]=inward(w);kept++;
  });
  history.push({before:physicalCount,after:kept,forward_pairs:total,largest});
  for(let round=1;round<64;round++){
    mass.fill(0);
    for(let i=0;i<kept;i++)mass[inside[i]]++;
    accumulate();
    const before=kept;
    let n=0;total=0;largest=0;
    for(let i=0;i<before;i++){
      const k=mass[available[i]];
      if(!k)continue;
      total+=k;largest=Math.max(largest,k);
      words[n]=words[i];available[n]=available[i];inside[n]=inside[i];n++;
    }
    kept=n;history.push({before,after:kept,forward_pairs:total,largest});
    if(kept===before||!kept)break;
  }
  return {history,words:words.subarray(0,kept),available:available.subarray(0,kept),inside:inside.subarray(0,kept)};
}

if(process.argv[1] && resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  const ref=JSON.parse(readFileSync(new URL('matrix/central-compatibility/symmetric-half-pruning.json',import.meta.url)));
  for (const pop of [22,21]){
    const result=symmetricCore(physicalWords,numericTriple(),pop);
    assert.deepEqual(result.history,ref.populations[pop]);
    console.log(JSON.stringify({population:pop,rounds:result.history}));
  }
}
