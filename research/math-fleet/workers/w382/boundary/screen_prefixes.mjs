import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';
import { boundaryPrefixMax, numericTriple, popcount } from './prefix_maxima.mjs';
import { maskCapacities } from '../census/catalogue_search.mjs';

function prefixWitnesses(maxima,threshold) {
  const length=maxima.length, arg=new Int32Array(length);
  for(let p=0;p<length;p++)arg[p]=maxima[p]>=threshold?p:-1;
  for(let d=1;d<length;d*=2)for(let b=0;b<length;b+=2*d)for(let j=b+d;j<b+2*d;j++){
    const smaller=arg[j-d];
    if(smaller>=0 && (arg[j]<0 || popcount(smaller)<popcount(arg[j])))arg[j]=smaller;
  }
  return arg;
}
function crossingRules(depth) {
  const rules=[];
  for(let d=1;3*d<45+depth;d++)for(let a=0;a+3*d<45+depth;a++){
    if(a>=45||a+3*d<45)continue;
    let lo=0,hi=0,right=0;
    for(const p of [a,a+d,a+2*d,a+3*d])if(p<32)lo|=1<<p;else if(p<45)hi|=1<<(p-32);else right|=1<<(p-45);
    if(popcount(right)>1)rules.push([lo,hi,right]);
  }
  // Pair obstructions require fewer recursive children.
  return rules.sort((a,b)=>popcount(a[2])-popcount(b[2]));
}
function screenEarly(words,maxima,threshold,fastBan) {
  const full=2**22-1, arg=prefixWitnesses(maxima,threshold),rules=crossingRules(22);
  const stats={left_population:null,right_population:threshold,words:0,forward:0,compatible:0,
    nodes:0,empty_nodes:0,hit_nodes:0,split_nodes:0,cached:0,largest_tree:0};
  const survivors=[], rejected=[];
  for(const word of words){
    stats.words++;
    const initial=full^fastBan(word);
    if(arg[initial]<0)continue;
    stats.forward++;
    const lo=word|0,hi=Math.floor(word/2**32),edges=[];
    for(const [l,h,r] of rules)if((lo&l)===l&&(hi&h)===h&&(initial&r)===r)edges.push(r);
    let thisTree=0;
    const invalid=new Set();
    function visit(mask) {
      thisTree++;stats.nodes++;
      const witness=arg[mask];
      if(witness<0){stats.empty_nodes++;return -1;}
      if(invalid.has(mask)){stats.cached++;return -1;}
      let obstacle=0;
      for(const edge of edges)if((witness&edge)===edge){obstacle=edge;break;}
      if(!obstacle){stats.hit_nodes++;return witness;}
      stats.split_nodes++;
      for(let live=obstacle;live;live&=live-1){
        const child=visit(mask^(live&-live));
        if(child>=0)return child;
      }
      invalid.add(mask);return -1;
    }
    const result=visit(initial);
    if(result>=0){stats.compatible++;survivors.push([word,result]);}
    else rejected.push([word,thisTree]);
    stats.largest_tree=Math.max(stats.largest_tree,thisTree);
  }
  return {stats,survivors,rejected};
}

export { crossingRules, prefixWitnesses, screenEarly };

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const ref = JSON.parse(readFileSync(new URL('crossing-prefix22.json',import.meta.url)));
  const raw = readFileSync(new URL('../census/population22.u64le',import.meta.url));
  assert.equal(createHash('sha256').update(raw).digest('hex'),ref.catalogue_sha256);
  const words = Array.from({length:raw.length/8},(_,i)=>Number(raw.readBigUInt64LE(8*i)));
  const cap = maskCapacities(20), maxima = new Uint8Array(2**22);
  for(let start=0;start<maxima.length;start+=65536){
    const part = boundaryPrefixMax({start,stop:start+65536},cap);
    maxima.set(part.maxima,start);
  }
  assert.equal(createHash('sha256').update(maxima).digest('hex'), ref.maxima_sha256);
  for(let k=19;k<=22;k++){
    const {stats,survivors} = screenEarly(words,maxima,k,numericTriple());
    stats.left_population=22;
    const hash=createHash('sha256'),pair=Buffer.alloc(16);
    for(const [w,q] of survivors){
      pair.writeBigUInt64LE(BigInt(w),0); pair.writeBigUInt64LE(BigInt(q),8); hash.update(pair);
      assert(maxima[q]>=k);
      const prefix=BigInt(w)|(BigInt(q)<<45n);
      for(let d=1n;3n*d<67n;d++)assert(!(prefix&(prefix>>d)&(prefix>>(2n*d))&(prefix>>(3n*d))));
    }
    stats.original_witness_stream_sha256=hash.digest('hex');
    assert.deepEqual(stats,ref.thresholds[k-19]);
    console.log(JSON.stringify(stats));
  }
}
