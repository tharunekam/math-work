import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { numericTriple, popcount } from './prefix_maxima.mjs';
import { maskCapacities } from '../census/catalogue_search.mjs';
import { crossingRules } from './screen_prefixes.mjs';
import { readForest, verifyForest } from './verify_tail.mjs';

function tailBans(left,early) {
  const base=2**22,mask=2**23-1;
  const chunks=[left%base,Math.floor(left/base)%base,Math.floor(left/2**44)+2*(early%2**21),early>>>21,0,0];
  function at(i){
    if(i < 0){if(i<=-23)return 0;return ((chunks[0]<<-i)&mask);}
    const block=Math.floor(i/22), shift=i-22*block;
    return ((chunks[block]>>>shift)|(chunks[block+1]<<(22-shift)))&mask;
  }
  let banned=0;
  for(let d=1;d<=33;d++)banned|=at(67-d)&at(67-2*d)&at(67-3*d);
  return banned;
}
function exactCap23() {
  const size=2**23, out=new Uint8Array(size);
  for(let w=1;w<size;w++){
    let clear=true;
    for(let d=1;3*d<23;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){clear=false;break;}
    if(clear)out[w]=popcount(w);
  }
  for(let b=1;b<size;b*=2)for(let p=0;p<size;p+=b*2)for(let j=p+b;j<p+2*b;j++)if(out[j-b]>out[j])out[j]=out[j-b];
  return out;
}
function rawSplitScreen(words,pop,threshold,caps,small,exact) {
  const size=2**22,full=size-1,tailFull=2**23-1, rules=crossingRules(22),ban=numericTriple();
  const count=new Uint8Array(size),free=new Uint8Array(size);
  for(let m=0;m<size;m++){
    count[m]=popcount(m);
    if(count[m]+caps[23]<threshold)continue;
    let good=true;
    for(let d=1;3*d<22;d++)if(m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d))){good=false;break;}
    if(good)free[m]=1;
  }
  if (threshold <= caps[23]) throw Error('empty early prefix requires separate checking');
  const kept=[], totals={left_population:pop,right_threshold:threshold,full_left_words:words.length,
    early_submasks:0,large_and_internally_free:0,free_first67:0,tail_population_sufficient:0,
    split_capacity_sufficient:0,exact_capacity_sufficient:0};
  return function run(start,stop) {
    for(let i=start;i<stop;i++){
      const w=words[i],open=full^ban(w),lo=w|0,hi=Math.floor(w/2**32);
      totals.early_submasks+=2**count[open];
      if(count[open]+caps[23]<threshold)continue;
      const edges=rules.filter(([l,h,r])=>(lo&l)===l&&(hi&h)===h&&(open&r)===r).map(x=>x[2]);
      for(let q=open;q;q=(q-1)&open){
        if(!free[q])continue;
        totals.large_and_internally_free++;
        if(edges.some(r=>(q&r)===r))continue;
        totals.free_first67++;
        const need=threshold-count[q],tail=tailFull^tailBans(w,q);
        if(popcount(tail)<need)continue;
        totals.tail_population_sufficient++;
        let bound=24;
        for(let mid=3;mid<=20;mid++){
          bound=Math.min(bound,small[tail&((1<<mid)-1)]+small[tail>>>mid]);
          if(bound<need)break;
        }
        if(bound<need)continue;
        totals.split_capacity_sufficient++;
        if(exact[tail]<need)continue;
        totals.exact_capacity_sufficient++;kept.push([w,q,tail,need]);
      }
    }return {totals,kept};
  }
}
export { rawSplitScreen, tailBans, exactCap23 };

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const bytes = readFileSync(new URL('../census/population22.u64le', import.meta.url));
  const expected = JSON.parse(readFileSync(new URL('raw22-19.json', import.meta.url)));
  assert.equal(createHash('sha256').update(bytes).digest('hex'), expected.input_sha256);
  const words = Array.from({length: bytes.length/8}, (_,i) => Number(bytes.readBigUInt64LE(i*8)));
  const {caps} = JSON.parse(readFileSync(new URL('../census/maxima-through-45.json', import.meta.url)));
  const scan = rawSplitScreen(words, 22, 19, caps, maskCapacities(20), exactCap23());
  const {totals, kept} = scan(0, words.length);
  assert.deepEqual(totals, expected.filter);
  const records = readForest();
  assert.deepEqual(records.map(record => record.slice(0,4)), kept);
  for (const [left,early,available] of kept) {
    const board = BigInt(left) | (BigInt(early) << 45n);
    let banned = 0n;
    for (let d=1n; d<=33n; d++) banned |= (board<<d) & (board<<(2n*d)) & (board<<(3n*d));
    assert.equal(available, (2**23-1) ^ Number((banned>>67n) & ((1n<<23n)-1n)));
  }
  assert.deepEqual(verifyForest(records), expected.forest);
  console.log(JSON.stringify(expected));
}
