/** Replay the size-12, 13 and 14 tail certificates from the original physical masks. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple,popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {endCatalogue,admissibleWithTail,upward} from './suffix14.mjs';

const read = relative => JSON.parse(readFileSync(new URL(relative, import.meta.url)));
function wordsDigest(values) {
  const digest=createHash('sha256'), word=Buffer.alloc(8);
  function add(value){word.writeBigUInt64LE(BigInt(value));digest.update(word);}
  if(values){for(const value of values)add(value);return digest.digest('hex');}
  return {add,finish:()=>digest.digest('hex')};
}
function suffixCompatibility(tails,counts,alpha,ks){
  const size=2**22,words=Math.ceil(tails.length/32);
  const low=new Uint32Array(2048*words),high=new Uint32Array(2048*words);
  for(let h=0;h<2048;h++){
    if(alpha[h]!==counts[h])continue;
    for(let i=0;i<tails.length;i++){
      const bit=1<<(i&31),base=h*words+(i>>>5),t=tails[i];
      if(admissibleWithTail(h,t))low[base]|=bit;
      if(admissibleWithTail(h<<11,t))high[base]|=bit;
    }
  }
  const output={};
  for(const k of ks){
    const exact=new Uint8Array(size),sample=[],checks=[],proofs=[];
    let tested=0,half_comparisons=0,nonempty=0,raw_survivors=0,witnesses=0;
    for(let q=0;q<size;q++){
      if(counts[q]!==k||alpha[q]!==k)continue;tested++;
      const lo=(q&2047)*words,hi=(q>>>11)*words;let first=-1;
      for(let b=0;b<words;b++){
        let active=low[lo+b]&high[hi+b];
        if(active!==0)nonempty++;half_comparisons++;raw_survivors+=popcount(active);
        if(first>=0)continue;
        for(;active;active&=active-1){
          const idx=32*b+31-Math.clz32(active&-active),t=tails[idx];
          if(!admissibleWithTail(q,t))continue;
          first=idx;break;
        }
      }
      if(first>=0){
        exact[q]=1;witnesses++;proofs.push([q,tails[first]]);
        if(sample.length<16)sample.push([q,tails[first]]);
      }
      if(tested%2111===0)checks.push([q,first]);
    }
    for(const [q,expect] of checks){
      let actual=-1;
      for(let i=0;i<tails.length;i++){
        const board=BigInt(q)|(BigInt(tails[i])<<22n);let valid=true;
        for(let d=1n;3n*d<45n;d++)if(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d))){valid=false;break;}
        if(valid){actual=i;break;}
      }
      if(actual!==expect)throw Error('independent extremal-tail search mismatch');
    }
    output[k]={exact,proofs,report:{early_size:k,free_early_masks:tested,tail_count:tails.length,
        bitset_words_consulted:half_comparisons,nonempty_words:nonempty,one_sided_pairs:raw_survivors,
        early_with_a_completion:witnesses,independent_linear_scans:checks.length,sample}};
  }
  return output;
}

function computeTailGroups(baseline, visitWords, bytesDigest, wordsDigest) {
  const full = 2**22-1, size = full+1;
  const catalogue=endCatalogue(), capacity=exactCap23(), counts=new Uint8Array(size);
  for(let m=1;m<size;m++)counts[m]=counts[m>>>1]+(m&1);
  const cap45=baseline.caps;
  function bestCut(m,target){
    for(let cut=0;cut<=23;cut++){
      const prefix=cut===23?(m+size):m%2**cut;
      if(capacity[prefix]+cap45[45-cut]<target)return true;
    }
    return false;
  }
  const ban=numericTriple(), report={split:[22,23],source:"All physical right-half configurations over two eleven-site initial groups and the 23-site tail.",groups:{},populations:{}};
  const data={};
  for(const t of [14,13,12]){
    data[t]=suffixCompatibility(catalogue[t],counts,capacity,[19-t,20-t]);
    report.groups[t]={};
    for(const k of [19-t,20-t]){
      const group=data[t][k];
      group.report.first_witness_sha256=wordsDigest(group.proofs.flat());
      report.groups[t][k]=group.report;
      upward(group.exact);
    }
  }
  for(const p of [21,22]){
    const target=41-p, a14=data[14][target-14].exact, a13=data[13][target-13].exact, a12=data[12][target-12].exact;
    const accepted=new Uint8Array(size),previous=new Uint8Array(size);
    let universe=0;
    for(let m=0;m<size;m++){
      const cheap=bestCut(m,target);
      previous[m]=cheap || (capacity[m]<=target-13 && !a14[m] && !a13[m]);
      accepted[m]=cheap || (capacity[m]<=target-12 && !a14[m] && !a13[m] && !a12[m]);
      if(accepted[m])universe++;
      if(previous[m]&&!accepted[m])throw Error("density filtration lost a predecessor");
    }
    const digest=wordsDigest(), examples=[];let count=0,added=0;
    visitWords(p,w=>{const m=full^ban(w);if(!accepted[m])return;count++;digest.add(w);
      if(!previous[m]){added++;if(examples.length<8 && !examples.some(([,prior])=>prior===m))examples.push([w,m]);}});
    report.populations[p]={left_population:p,right_threshold:target,maximum_early:target-12,checked_allowance_masks:size,
      covered_availabilities:universe,covered_left_halves:count,added_over_13:added,word_sha256:digest.finish(),availability_bytes_sha256:bytesDigest(accepted),new_examples:examples};
  }
  return report;
}

const result=computeTailGroups(read('../census/maxima-through-45.json'),physicalWords,
  bytes=>createHash('sha256').update(bytes).digest('hex'),wordsDigest);
assert.deepEqual(result,read('suffix12.json'));
console.log(JSON.stringify(result,null,2));
