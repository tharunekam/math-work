import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import assert from 'node:assert/strict';
import {numericTriple,popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {physicalWords} from '../census/physical_words.mjs';

function endCatalogue() {
  const bySize=Array.from({length:24},()=>[]);
  for(let t=0;t<2**23;t++){
    const n=popcount(t);if(n<12)continue;let alive=true;
    for(let d=1;3*d<23;d++)if(t&(t>>>d)&(t>>>(2*d))&(t>>>(3*d))){alive=false;break;}
    if(alive)bySize[n].push(t);
  }
  return bySize;
}
function earlyProjected(t){
  let banned=0;
  for(let i=0;i<22;i++)for(let d=1;i+3*d<45;d++){
    if(i+d<22)continue;
    const positions=[i+d-22,i+2*d-22,i+3*d-22];
    if(positions.every(j=>t&(1<<j))){banned|=1<<i;break;}
  }
  return banned;
}
function admissibleWithTail(q,t){
  const lo=(q|((t&1023)<<22))>>>0,hi=t>>>10;
  function shifted(d){return d===0?lo:d<32?((lo>>>d)|(hi<<(32-d))):hi>>>(d-32);}
  for(let d=1;3*d<45;d++){
    if(lo&shifted(d)&shifted(2*d)&shifted(3*d))return false;
    if(3*d<13&&(hi&(hi>>>d)&(hi>>>(2*d))&(hi>>>(3*d))))return false;
  }
  return true;
}
function upward(data){const n=data.length;for(let b=1;b<n;b*=2)for(let p=0;p<n;p+=b*2)for(let i=p+b;i<p+2*b;i++)data[i]|=data[i-b];}

export {endCatalogue,earlyProjected,admissibleWithTail,upward};

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
  const spec=read('suffix14.json'),caps=read('../census/maxima-through-45.json').caps;
  const ends=endCatalogue(),alpha=exactCap23(),size=2**22,full=size-1,tail=ends[14],proj=tail.map(earlyProjected);
  assert.deepEqual(tail,spec.tail14);assert.deepEqual(proj,spec.forbidden_early);
  for(const k of [12,13,14])assert.equal(ends[k].length,spec.exact_counts[k]);
  assert(ends.slice(15).every(row=>row.length===0));
  const field=Buffer.alloc(8);function add(hash,n){field.writeBigUInt64LE(BigInt(n));hash.update(field);}
  for(const left of [21,22]){
    const want=spec.cases[left],target=41-left,k=target-14,selected=new Uint8Array(size),simple=new Uint8Array(size);
    const pairs=createHash('sha256'),accepted=createHash('sha256');
    let all=0,free=0,cross=0,both=0;
    for(let q=0;q<size;q++){
      if(popcount(q)!==k)continue;all++;
      if(alpha[q]!==k)continue;free++;
      for(let j=0;j<tail.length;j++){
        if(q&proj[j])continue;
        cross++;simple[q]=1;
        if(!admissibleWithTail(q,tail[j]))continue;
        const board=BigInt(q)|(BigInt(tail[j])<<22n);
        for(let d=1n;3n*d<45n;d++)assert.equal(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)),0n);
        both++;selected[q]=1;add(pairs,q);add(pairs,tail[j]);
      }
    }
    assert.deepEqual([all,free,cross,both],[want.unrestricted_subsets,want.internally_free,want.forward_triplet_survivors,want.exact_joint_pairs]);
    assert.equal(selected.reduce((a,b)=>a+b),want.distinct_joint_prefixes);
    assert.equal(simple.reduce((a,b)=>a+b),want.distinct_triplet_prefixes);
    assert.equal(pairs.digest('hex'),want.physical_pairs_sha256);
    upward(selected);upward(simple);
    const result=new Uint8Array(size),old=new Uint8Array(size),easy=new Uint8Array(size);
    for(let a=0;a<size;a++){
      let price=24;
      for(let j=1;j<=23;j++)price=Math.min(price,alpha[(a|size)&(2**j-1)]+caps[45-j]);
      old[a]=Number(price<target);
      result[a]=Number(old[a]||(alpha[a]<=k&&!selected[a]));
      easy[a]=Number(old[a]||(alpha[a]<=k&&!simple[a]));
    }
    assert.equal(result.reduce((a,b)=>a+b),want.numeric_accepted_availabilities);
    assert.equal(easy.reduce((a,b)=>a+b),want.triplet_accepted_availabilities);
    const ban=numericTriple();let n=0,newly=0,cheap=0;
    physicalWords(left,w=>{const a=full^ban(w);if(!result[a])return;
      n++;add(accepted,w);if(!old[a])newly++;if(easy[a])cheap++;});
    assert.equal(accepted.digest('hex'),want.accepted_left_sha256);
    assert.deepEqual([n,newly,cheap],[want.physical_left_halves_covered,want.new_over_cut23,want.triplet_halves_covered]);
    console.log(JSON.stringify({left,covered:n,new_over_cut23:newly}));
  }
}
