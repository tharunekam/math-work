"use strict";
const assert=require("node:assert/strict");

// The 16-phase actual prefix before the first binary fork.
function stationaryWords(width) {
  let a=[0], b=[1];
  const words=[65535];
  for(let j=2;j<=width;++j) {
    const integrate=initial=>{
      let bit=initial, word=[];
      for(let t=0;t<a.length;++t) {
        word.push(bit);
        bit=a[t]^(b[t]|bit);
      }
      return [word,bit];
    };
    const [zero,ez]=integrate(0), [one,eo]=integrate(1);
    let word;
    if(ez===eo) word=ez?one:zero;
    else if(ez) {
      a=a.concat(a);b=b.concat(b);word=zero.concat(one);
    } else throw Error("unexpected earlier identity fork");
    let mask=0;
    for(let t=0;t<16;++t) mask|=word[t%word.length]<<t;
    words.push(mask);
    a=b;b=word;
  }
  assert.equal(b.length,16);
  assert.equal(words[width-1],0);
  return words;
}

// For an arbitrary right boundary comprising the bits at j−1 and j,
// y_j gives the bit at j−2 using left permutivity. Track the full set of
// boundary pairs, encoded by a four-bit mask.
const table=Array.from({length:2},(_,y)=>Array.from({length:16},(_,mask)=>{
  let out=0;
  for(let pair=0;pair<4;++pair) if((mask>>>pair)&1) {
    const middle=pair>>>1, right=pair&1;
    const left=y^(middle|right);
    out|=1<<((left<<1)|middle);
  }
  return out;
}));

const width=53208, words=stationaryWords(width);
const result=[];
for(let phase=0;phase<16;++phase) {
  let known=width, depth=0;
  const losses=[];
  for(;;) {
    const t=((phase-depth)%16+16)%16;
    let possible=15, j=known-1;
    while(j>=2 && (possible&(possible-1))) {
      possible=table[(words[j]>>>t)&1][possible];
      --j;
    }
    if(possible&(possible-1)) break;
    const next=j+1;
    assert(next>=2 && next<known);
    losses.push(known-next);
    known=next;
    ++depth;
  }
  result.push({phase,depth,remaining:known,maximumLoss:Math.max(...losses)});
}
assert.deepEqual(result.map(x=>x.depth),
  [4843,4844,4845,4846,4831,4832,4833,4834,4835,4836,4837,4838,4839,4840,4841,4842]);
console.log(JSON.stringify({width,period:16,result},null,2));
