/** Read the sorted physical witnesses and recover all clipped maxima. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {maskCapacities} from '../census/catalogue_search.mjs';
import {boundaryPrefixMax,popcount} from './prefix_maxima.mjs';

const read=name=>readFileSync(new URL(name,import.meta.url));
const sha=data=>createHash('sha256').update(data).digest('hex');
export function witnesses() {
  const plan=JSON.parse(read('right-witnesses/manifest.json'));
  const maxima=new Uint8Array(2**22),tails=new Uint32Array(maxima.length);
  let stop=0,entries=0;
  for(const part of plan.parts){
    assert.equal(part.first,stop);
    const bytes=read('right-witnesses/'+part.name);
    assert.equal(bytes.length,part.bytes);
    assert.equal(sha(bytes),part.sha256);
    assert.equal(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex'),part.blob);
    let i=0,q=part.first-1,here=0;
    while(i<bytes.length){
      let gap=0,power=1,byte;
      do{
        assert(i<bytes.length && power<=2**21);
        byte=bytes[i++];gap+=(byte&127)*power;power*=128;
      }while(byte>=128);
      assert(gap>0 && (power===128 || byte>0));
      q+=gap;assert(q>=part.first && q<part.stop && i+3<=bytes.length);
      const t=bytes[i]+256*bytes[i+1]+65536*bytes[i+2];i+=3;assert(t<2**23);
      const n=popcount(q)+popcount(t);assert(n>=plan.threshold && n<=plan.ceiling);
      const word=BigInt(q)|(BigInt(t)<<22n);
      for(let d=1n;3n*d<45n;d++)assert.equal(word&(word>>d)&(word>>(2n*d))&(word>>(3n*d)),0n);
      maxima[q]=n;tails[q]=t;here++;
    }
    assert.equal(here,part.entries);entries+=here;stop=part.stop;
  }
  assert.equal(stop,maxima.length);assert.equal(entries,plan.physical_witnesses);
  assert.equal(sha(maxima),plan.maxima_sha256);
  const original=JSON.parse(read('prefix-maxima.json'));
  assert.equal(sha(maxima),original.maxima_digest);
  assert.equal(entries,original.exact_prefixes[0]);
  return {maxima,tails,plan};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const {maxima,tails,plan}=witnesses(),cap=maskCapacities(20);let nodes=0;
  for(let start=0;start<maxima.length;start+=65536){
    const run=boundaryPrefixMax({start,stop:start+65536,recordWitness:true},cap);
    assert.deepEqual(run.maxima,maxima.subarray(start,start+65536));
    assert.deepEqual(run.tails,tails.subarray(start,start+65536));
    nodes+=run.nodes;
  }
  assert.equal(nodes,plan.nodes);
  console.log(JSON.stringify({nodes,physical_maxima:plan.physical_witnesses,maxima_sha256:plan.maxima_sha256}));
}
