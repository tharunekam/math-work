import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple,popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {endCatalogue,earlyProjected,admissibleWithTail,upward} from './suffix14.mjs';

const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)));
const expected=read('suffix13.json'),caps=read('../census/maxima-through-45.json').caps;
const alpha=exactCap23(),ends=endCatalogue(),size=2**22,full=size-1,old=new Uint8Array(size);
for(let a=0;a<size;a++){
  let v=24;
  for(let j=1;j<=23;j++)v=Math.min(v,alpha[(a|size)&((1<<j)-1)]+caps[45-j]);
  old[a]=v;
}
const numericBan=numericTriple(),u64=Buffer.alloc(8);
function put(h,n){u64.writeBigUInt64LE(BigInt(n));h.update(u64);}
for(const left of [21,22]){
  const target=41-left,flags={},triples={};
  for(const e of [14,13]){
    const tails=ends[e],bans=tails.map(earlyProjected),sizeNeeded=target-e;
    const good=new Uint8Array(size),local=new Uint8Array(size),hash=createHash('sha256');
    let inputs=0,pre=0,pairs=0;
    for(let q=0;q<size;q++){
      if(popcount(q)!==sizeNeeded||alpha[q]!==sizeNeeded)continue;inputs++;
      for(let j=0;j<tails.length;j++){
        if(q&bans[j])continue;pre++;local[q]=1;
        if(!admissibleWithTail(q,tails[j]))continue;
        pairs++;good[q]=1;put(hash,q);put(hash,tails[j]);
      }
    }
    if(e===13){
      const want=expected.cases[left];
      assert.deepEqual([inputs,pre,pairs],[want.internally_free_early,want.three_late_survivors,want.exact_pairs]);
      assert.equal(hash.digest('hex'),want.physical_pairs_sha256);
      assert.equal(local.reduce((a,b)=>a+b),want.distinct_triple_early);
      assert.equal(good.reduce((a,b)=>a+b),want.distinct_physical_early);
    }
    upward(good);upward(local);flags[e]=good;triples[e]=local;
  }
  const k=target-13,good=new Uint8Array(size),cheap=new Uint8Array(size);
  for(let a=0;a<size;a++){
    good[a]=Number(old[a]<target||(!flags[14][a]&&(alpha[a]<k||(alpha[a]===k&&!flags[13][a]))));
    cheap[a]=Number(old[a]<target||(!triples[14][a]&&(alpha[a]<k||(alpha[a]===k&&!triples[13][a]))));
  }
  const want=expected.cases[left],hash=createHash('sha256');let n=0,c=0;
  assert.equal(good.reduce((a,b)=>a+b),want.numerical_universe_covered);
  assert.equal(cheap.reduce((a,b)=>a+b),want.three_late_universe_covered);
  physicalWords(left,w=>{const a=full^numericBan(w);if(good[a]){n++;put(hash,w);}if(cheap[a])c++;});
  assert.equal(n,want.physical_halves);assert.equal(c,want.three_late_halves);
  assert.equal(hash.digest('hex'),want.original_halves_sha256);
  console.log(JSON.stringify({left,covered:n,three_late:c}));
}
