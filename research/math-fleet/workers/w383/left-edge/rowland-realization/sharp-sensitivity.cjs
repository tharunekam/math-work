"use strict";
const assert = require("node:assert/strict");
const crypto = require("node:crypto");

// Build all 894235 initial bits from one time slice on the last period-32 branch.
function latestSeed() {
  const choices="11110110101";
  let a=[0], b=[1], used=0;
  const bits=["1"];
  const integrate=(first,second,start)=>{
    const word=[];
    let c=start;
    for(let t=0;t<first.length;t++) {
      word.push(c);
      c=first[t]^(second[t]|c);
    }
    return [word,c];
  };
  for(let col=2;col<=894235;col++) {
    let [zero,ez]=integrate(a,b,0), [one,eo]=integrate(a,b,1), next;
    if(ez===eo) next=ez?one:zero;
    else if(ez) {
      assert(a.length<16,"early period-32 transition on chosen branch");
      a=a.concat(a); b=b.concat(b);
      next=zero.concat(one);
    } else {
      assert(used<choices.length,"unrecorded fork");
      next=choices[used++] === "1" ? one : zero;
    }
    bits.push(String(next[0]));
    a=b; b=next;
  }
  assert.equal(used,choices.length);
  return BigInt("0b"+bits.reverse().join(""));
}

function evolve(seed,width,steps) {
  const mask=(1n<<BigInt(width))-1n;
  let x=seed&mask;
  for(let i=0;i<steps;i++) x=((x<<2n)^((x<<1n)|x))&mask;
  return x;
}

function verifyFirst32(seed,width,from,expectedWord) {
  const start=evolve(seed,width,from);
  const half=evolve(start,width,16), end=evolve(half,width,16);
  const bit=1n<<BigInt(width-1);
  assert.equal(start,end);
  assert.equal(start^half,bit);
  let state=start,word=0;
  for(let t=0;t<32;t++) {
    if(state&bit) word=(word|(1<<t))>>>0;
    state=evolve(state,width,1);
  }
  assert.equal(word,expectedWord);
  return {width,from,period:32,topWord:word,halfXorBit:width-1};
}

const latest=latestSeed(), earliest=latest^(1n<<53208n);
const last=verifyFirst32(latest,894236,0,1970637450);
const first=verifyFirst32(earliest,87868,46234,217903875);
assert.equal(evolve(earliest,87868,46234),evolve(1n,87868,117324));
console.log(JSON.stringify({last,first,first32Spread:last.width-first.width,
  toggleZeroBased:53208, latestSeedHexDigits:latest.toString(16).length,
  latestSeedSha256OfLowercaseUnpaddedHex:crypto.createHash("sha256")
    .update(latest.toString(16),"ascii").digest("hex"),
  sameSingletonRegisterAt:[46234,117324]},null,2));
