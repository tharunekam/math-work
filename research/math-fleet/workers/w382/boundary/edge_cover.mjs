import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {coreSolver} from './positive_suffix.mjs';

function edgeCover(population,depth,counts,solver) {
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
  descend(0,2**depth,0,0,null);
  if(covered+live!==prefix.at(-1))throw Error('incomplete partition');
  return {population,depth,physical:prefix.at(-1),calls,retained,covered,live,closed,open};
}

export {edgeCover};
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const pop=Number(process.argv[2]), depth=Number(process.argv[3]);
  assert([21,22].includes(pop) && depth>=1 && depth<=23);
  const record=JSON.parse(readFileSync(new URL('edge/p'+pop+'-d'+depth+'.json',import.meta.url)));
  const counts=new Uint32Array(2**depth);
  physicalWords(pop,w=>counts[Math.floor(w/2**(45-depth))]++);
  const got=edgeCover(pop,depth,counts,coreSolver(pop,exactCap23()));
  assert.deepEqual(got,record);
  console.log(JSON.stringify({population:pop,depth,closed_patterns:got.closed.length,
    covered_left:got.covered,other_left:got.live,explicit_right_witnesses:got.open.length}));
}
