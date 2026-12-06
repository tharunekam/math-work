/**** Capacities on an early 22-site mask plus each of the following eight unrestricted sites. ****/
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {exactCap23} from './raw_split.mjs';
import {numericTriple} from './prefix_maxima.mjs';
function clippedProfiles(tailWidth,countEarly) {
  const size=2**22, n=22+tailWidth;
  const third=Array.from({length:tailWidth},()=>[]);
  for(let d=1;3*d<n;d++)for(let a=0;a+3*d<n;a++){
    if(a+2*d<22)continue;
    let early=0,late=0;
    for(const i of [a,a+d,a+2*d]){
      if(i<22)early|=1<<i;else late|=1<<(i-22);
    }
    third[a+2*d-22].push([early,late,1<<(a+3*d-22)]);
  }
  const answer=Array.from({length:tailWidth},()=>new Uint8Array(size));
  const local=new Uint8Array(tailWidth),active=third.map(()=>[]);let original=0,nodes=0;
  const clipped=(q,shift)=>shift<22?q>>>(22-shift):q<<(shift-22);
  for(let q=0;q<size;q++){
    let free=true;
    for(let d=1;3*d<22;d++)if(q&(q>>>d)&(q>>>(2*d))&(q>>>(3*d))){free=false;break;}
    if(!free)continue;
    original++;let excluded=0;
    for(let d=1;3*d<n;d++)excluded|=clipped(q,d)&clipped(q,2*d)&clipped(q,3*d);
    for(let j=0;j<tailWidth;j++){const list=active[j];list.length=0;for(const row of third[j])if((q&row[0])===row[0])list.push(row);}
    local.fill(0);
    function visit(j,selected,ban,used){
      nodes++;
      if(j>=tailWidth)return;
      if(used>local[j])local[j]=used;
      visit(j+1,selected,ban,used);
      if(ban&(1<<j))return;
      const w=selected|(1<<j);let blocked=ban;
      for(const [,r,no] of active[j])if((w&r)===r)blocked|=no;
      if(used+1>local[j])local[j]=used+1;
      visit(j+1,w,blocked,used+1);
    }
    visit(0,0,excluded,0);
    const early=countEarly[q];
    for(let j=0;j<tailWidth;j++)answer[j][q]=early+local[j];
  }
  for(const table of answer){
    for(let bit=1;bit<size;bit*=2){
      for(let offset=0;offset<size;offset+=2*bit){
        for(let i=offset+bit;i<offset+2*bit;i++)if(table[i-bit]>table[i])table[i]=table[i-bit];
      }
    }
  }
  return {answer,original,nodes};
}
const read=p=>readFileSync(new URL(p,import.meta.url)),caps=JSON.parse(read('../census/maxima-through-45.json')).caps;
const spec=JSON.parse(read('clipped-30.json')),size=2**22,pc=new Uint8Array(size);
for(let m=1;m<size;m++)pc[m]=1+pc[m&(m-1)];
const {answer,original,nodes}=clippedProfiles(8,pc),alpha=exactCap23();
assert.equal(original,spec.physical_early_words);assert.equal(nodes,spec.physical_search_nodes);
const sha=data=>createHash('sha256').update(data).digest('hex');
assert.deepEqual(answer.map(sha),spec.cutoff_table_sha256);
const upper=new Uint8Array(size),cut=new Uint8Array(size),hist=Array(25).fill(0);
for(let a=0;a<size;a++){
  assert.equal(answer[0][a],alpha[a|size]);
  let bound=24,best=0;
  for(let j=1;j<=30;j++){
    const early=j<=22?alpha[a&((1<<j)-1)]:answer[j-23][a];
    const price=early+caps[45-j];
    if(price<bound){bound=price;best=j;}
  }
  upper[a]=bound;cut[a]=best;hist[bound]++;
}
assert.deepEqual(hist,spec.upper_histogram);assert.equal(sha(upper),spec.envelope_sha256);
const ban=numericTriple();
for(const population of [21,22]){
  const field=Buffer.alloc(8),digest=createHash('sha256'),patterns=new Set(),cuts=Array(31).fill(0);let total=0;
  const take=w=>{const a=(size-1)^ban(w);if(upper[a]>40-population)return;
    total++;patterns.add(a);cuts[cut[a]]++;field.writeBigUInt64LE(BigInt(w));digest.update(field);};
  if(population===22){
    const data=read('../census/population22.u64le');assert.equal(sha(data),'cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0');
    for(let offset=0;offset<data.length;offset+=8)take(Number(data.readBigUInt64LE(offset)));
  }else{
    const root='../census/population21/',manifest=JSON.parse(read(root+'manifest.json'));
    for(const c of manifest.chunks){const data=read(root+c.name);assert.equal(sha(data),c.sha256);
      let w=c.prior,g=0,place=1,k=0;
      for(const byte of data){g+=(byte&127)*place;if(byte>=128){place*=128;continue;}
        w+=g;take(w);k++;g=0;place=1;}
      assert.equal(w,c.last);assert.equal(k,c.stop-c.first);assert.equal(place,1);
    }
  }
  const expected=spec.populations[population];assert.equal(total,expected.covered);
  assert.deepEqual(cuts,expected.first_optimal_cut);assert.equal(digest.digest('hex'),expected.word_sha256);
  assert.equal(patterns.size,expected.distinct_early_available);
  console.log(JSON.stringify({population,total,patterns:patterns.size}));
}
