/** Regenerate the original two-sided populations before checking the remaining crossings. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';

const read = name => readFileSync(new URL(name, import.meta.url));
const record = JSON.parse(read('crossing-residuals.json'));

function reflect45(w) {
  let reversed=0;
  for(let site=0;site<45;site++){reversed=2*reversed+w%2;w=Math.floor(w/2);}
  return reversed;
}

function twoSidedPropagation(first, second, width) {
  const size = 2**width, full = size-1;
  let a=Uint32Array.from({length:first.ban.length},(_,i)=>i), b=Uint32Array.from({length:second.ban.length},(_,i)=>i);
  function support(bank, active) {
    const bits=new Uint32Array(size/32);
    for(const i of active){const m=bank.end[i]&full;bits[m>>>5]|=1<<(m&31);}
    const masks=[0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff];
    for(let j=0;j<width;j++){const step=2**j;
      if(j<5){for(let k=0;k<bits.length;k++)bits[k]|=(bits[k]&masks[j])<<step;}
      else{const d=step>>>5;for(let z=0;z<bits.length;z+=2*d)for(let k=z+d;k<z+2*d;k++)bits[k]|=bits[k-d];}}
    return bits;
  }
  const trace=[];
  while(a.length&&b.length){
    const aa=support(first,a),bb=support(second,b);
    function prune(active,bank,table){let k=0;for(const i of active){const u=full^(bank.ban[i]&full);if((table[u>>>5]>>>(u&31))&1)active[k++]=i;}return active.subarray(0,k);}
    const x=prune(a,first,bb),y=prune(b,second,aa);
    trace.push([x.length,y.length]);if(x.length===a.length&&y.length===b.length){a=x;b=y;break;}a=x;b=y;
  }
  return {trace,a,b};
}

function remainingPairs(words) {
  const width=22, size=2**22, full=size-1;
  const rev=new Uint16Array(2048);
  for(let x=1;x<2048;x++)rev[x]=((x&1)<<10)|(rev[x>>>1]>>>1);
  const ban=numericTriple(), bs=new Uint32Array(words.length), es=new Uint32Array(words.length);
  const offsets=new Uint32Array(size+1),leftHead=new Int32Array(size).fill(-1),
        nextLeft=new Int32Array(words.length), bucket=new Uint32Array(words.length);
  for(let i=0;i<words.length;i++){
    const top=Math.floor(words[i]/2**23);
    es[i]=rev[top>>>11]|(rev[top&2047]<<11);bs[i]=ban(words[i]);
    offsets[es[i]+1]++; const avail=full^bs[i];nextLeft[i]=leftHead[avail];leftHead[avail]=i;
  }
  for(let i=0;i<size;i++)offsets[i+1]+=offsets[i];
  const cursor=offsets.slice();for(let i=0;i<words.length;i++)bucket[cursor[es[i]]++]=i;
  let forward=0,both=0,diagonal=0,rejected=0,subsets=0;const pairs=[];
  const frequent=new Map(),allCuts=[];
  for(let available=0;available<size;available++){
    if(leftHead[available]<0)continue;
    let shape=available;
    do{
      subsets++;
      for(let k=offsets[shape];k<offsets[shape+1];k++){
        const r=bucket[k],rightBan=bs[r];
        for(let l=leftHead[available];l>=0;l=nextLeft[l]){
          forward++;
          if(rightBan&es[l])continue;
          both++;
          if(l===r)diagonal++;
          if(l>r)continue;
          const w=BigInt(words[l])|(BigInt(reflect45(words[r]))<<45n);
          const cuts=[];
          for(let d=1n;3n*d<90n;d++){
            let hits=w&(w>>d)&(w>>(2n*d))&(w>>(3n*d));
            while(hits){const b=hits&-hits;hits^=b;const a=b.toString(2).length-1;
              if(!(a+Number(d)<45&&a+2*Number(d)>=45))throw Error('unexpected progression type');
              const c=90*Number(d)+a;cuts.push(c);frequent.set(c,(frequent.get(c)||0)+1);}
          }
          if(!cuts.length)throw Error('surviving pair '+words[l]+','+words[r]);
          rejected++;pairs.push([words[l],words[r],cuts[0]]);allCuts.push(cuts);
        }
      }
      if(!shape)break;
      shape=(shape-1)&available;
    }while(true);
  }
  const selected=[];let pending=allCuts;
  while(pending.length){const count=new Map();for(const list of pending)for(const cut of list)count.set(cut,(count.get(cut)||0)+1);
    let best=-1,most=0;for(const [a,n] of count)if(n>most||(n===most&&a<best)){best=a;most=n;}
    selected.push([best%90,Math.floor(best/90),most]);pending=pending.filter(x=>!x.includes(best));}
  pairs.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  return {facts:{profiles:words.length,forward,both,diagonal,unordered_rejected:rejected,availability_subsets:subsets,distinct_crossings:frequent.size,greedy_cover:selected},pairs};
}

function population(size, length) {
  const words = new Float64Array(length);
  const ban = new Uint32Array(length);
  const end = new Uint32Array(length);
  const excluded = numericTriple();
  const reverse = new Uint16Array(2048);
  for (let i=1; i<reverse.length; i++) reverse[i] = ((i&1)<<10) | (reverse[i>>>1]>>>1);
  let i=0;
  physicalWords(size, w => {
    assert(i < length);
    const top = Math.floor(w / 2**23);
    words[i] = w;
    ban[i] = excluded(w);
    end[i] = reverse[top>>>11] | (reverse[top&2047]<<11);
    i++;
  });
  assert.equal(i,length);
  return {words,ban,end};
}

const first = population(22,265779), second = population(21,8281508);
const mixed = twoSidedPropagation(first,second,22);
assert.deepEqual(mixed.trace,record.propagation['22,21'].trace);
const remaining = [];
for (const i of mixed.a) {
  for (const j of mixed.b) {
    if (!(first.ban[i] & second.end[j]) && !(second.ban[j] & first.end[i])) {
      remaining.push([first.words[i],second.words[j]]);
    }
  }
}
assert.deepEqual(remaining,record.asymmetric_witnesses.map(([l,r]) => [l,r]));

const equal = twoSidedPropagation(second,second,22);
assert.deepEqual(equal.trace,record.propagation['21,21'].trace);
const core = Array.from(equal.a, i => second.words[i]);
assert.deepEqual(equal.a,equal.b);
const computed = remainingPairs(core);
assert.deepEqual(computed.facts,record.equal_population);
const raw = computed.pairs.map(row => row.join(' ')).join('\n') + '\n';
assert.equal(createHash('sha256').update(raw).digest('hex'),record.unordered21_witnesses_sha256);
assert(read('crossing-residuals21.tsv').equals(Buffer.from(raw,'ascii')));
console.log(JSON.stringify({mixed:mixed.trace,equal:equal.trace,facts:computed.facts}));
