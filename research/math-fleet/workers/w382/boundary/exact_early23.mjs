import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {exactCap23} from './raw_split.mjs';
import {numericTriple} from './prefix_maxima.mjs';

const read = p => readFileSync(new URL(p,import.meta.url));
const caps=JSON.parse(read('../census/maxima-through-45.json')).caps,alpha=exactCap23();
const reference=JSON.parse(read('exact-early23.json'));
const size=2**22,upper=new Uint8Array(size),cut=new Uint8Array(size),hist=Array(25).fill(0);
for(let a=0;a<size;a++){
  let bound=24,j0=0;
  for(let j=1;j<=23;j++){
    const b=alpha[(a|size)&(2**j-1)]+caps[45-j];
    if(b<bound){bound=b;j0=j;}
  }
  upper[a]=bound;cut[a]=j0;hist[bound]++;
}
assert.equal(createHash('sha256').update(upper).digest('hex'),reference.bound_sha256);
assert.deepEqual(hist,reference.upper_envelope_histogram);
const ban=numericTriple();
for(const population of [21,22]){
  const field=Buffer.alloc(8),digest=createHash('sha256'),hist=Array(25).fill(0),cuts=Array(24).fill(0),patterns=new Set();
  let n=0;
  function accept(word){
    const available=(size-1)^ban(word),bound=upper[available];hist[bound]++;
    if(bound>40-population)return;
    n++;patterns.add(available);cuts[cut[available]]++;
    field.writeBigUInt64LE(BigInt(word));digest.update(field);
  }
  if(population===22){
    const raw=read('../census/population22.u64le');
    assert.equal(createHash('sha256').update(raw).digest('hex'),'cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0');
    for(let i=0;i<raw.length;i+=8)accept(Number(raw.readBigUInt64LE(i)));
  }else{
    const base='../census/population21/',manifest=JSON.parse(read(base+'manifest.json'));
    for(const chunk of manifest.chunks){
      const raw=read(base+chunk.name);
      assert.equal(createHash('sha256').update(raw).digest('hex'),chunk.sha256);
      let prior=chunk.prior,delta=0,scale=1,count=0;
      for(const byte of raw){delta+=(byte&127)*scale;if(byte>=128){scale*=128;continue;}
        assert(delta>0);prior+=delta;accept(prior);delta=0;scale=1;count++;}
      assert.equal(scale,1);assert.equal(prior,chunk.last);assert.equal(count,chunk.stop-chunk.first);
    }
  }
  const want=reference.populations[population];
  assert.equal(n,want.covered);assert.equal(patterns.size,want.distinct_patterns);
  assert.equal(digest.digest('hex'),want.word_sha256);
  assert.deepEqual(hist,want.bound_histogram);assert.deepEqual(cuts,want.first_optimal_cut);
  console.log(JSON.stringify({population,covered:n,patterns:patterns.size}));
}
