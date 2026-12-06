import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {coreSolver} from './positive_suffix.mjs';

function refineEdge(population,depth,counts,solver,previous,lane,lanes) {
  const contains=(mask,witness)=>{
    const x=BigInt(mask)|(BigInt(witness.q)<<45n)|(BigInt(witness.r)<<67n);
    for(let d=1n;3n*d<90n;d++)if(x&(x>>d)&(x>>(2n*d))&(x>>(3n*d)))return false;
    return true;
  };
  const prefix=new Float64Array(counts.length+1);
  for(let i=0;i<counts.length;i++)prefix[i+1]=prefix[i]+counts[i];
  const closed=[],open=[];let calls=0,retained=0,covered=0,live=0;
  function descend(k,length,level,word,witness){
    const size=prefix[k+length]-prefix[k];
    if(!size)return;
    if(!witness || !contains(word,witness)){
      calls++;const result=solver.rejects(word);
      if(result.rejected){closed.push([word,k,length,level,size]);covered+=size;return;}
      witness=result;
    }else retained++;
    if(length===1){open.push([k,size,witness.q,witness.r]);live+=size;return;}
    const half=length/2;descend(k,half,level+1,word,witness);
    descend(k+half,half,level+1,word+2**(44-level),witness);
  }
  const factor=2**(depth-previous.depth);
  let physical=0;
  for(const [key,count,q,r] of previous.open)if(key%lanes===lane){
    const start=key*factor,word=key*2**(45-previous.depth);
    if(prefix[start+factor]-prefix[start]!==count)throw Error('source physical counts changed');
    if(!contains(word,{q,r}))throw Error('parent witness fails');
    physical+=count;descend(start,factor,previous.depth,word,{q,r});
  }
  if(covered+live!==physical)throw Error('incomplete partition');
  return {population,depth,from_depth:previous.depth,lane,lanes,physical,calls,retained,covered,live,closed,open};
}

export {refineEdge};
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const pop=Number(process.argv[2]),depth=16,lane=Number(process.argv[3]);
  assert([21,22].includes(pop) && Number.isInteger(lane) && lane>=0 && lane<4);
  const read=name=>JSON.parse(readFileSync(new URL('edge/'+name,import.meta.url)));
  const previous=read('p'+pop+'-d12.json'),expected=read('p'+pop+'-d16-'+lane+'.json');
  const counts=new Uint32Array(2**depth);
  physicalWords(pop,w=>counts[Math.floor(w/2**(45-depth))]++);
  const result=refineEdge(pop,depth,counts,coreSolver(pop,exactCap23()),previous,lane,4);
  assert.deepEqual(result,expected);
  console.log(JSON.stringify({population:pop,lane,extra_covered:result.covered,
    physical_prefixes_without_a_20_or_19_point_extension:result.closed.length}));
}
