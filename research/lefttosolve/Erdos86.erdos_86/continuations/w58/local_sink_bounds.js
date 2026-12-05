"use strict";

function assert(c, label) { if (!c) throw Error(label); }
function pop(x) { let s=0; for (;x;x&=x-1) ++s; return s; }
function signs(n, mask) {
  const size=1<<n, out=new Uint32Array(size);
  for (let x=0;x<size;++x) {
    let retained=0;
    for (let i=0;i<n;++i) {
      const bit=1<<i, endpoint=(x&(bit-1)) + ((x>>>(i+1))<<i);
      const pos=i*(size/2)+endpoint;
      if ((mask>>>pos)&1) retained |= bit;
    }
    out[x]=retained ^ ((pop(x)&1) ? size-1 : 0);
  }
  return out;
}
function verifyQ3() {
  let actual=0,maxAbsoluteSignedSum=0;
  for (let mask=0;mask<(1<<12);++mask) {
    const out=signs(3,mask);
    let good=true;
    for (let S=1;S<8;++S) for (let x=0;x<8;++x) if (!(x&S)) {
      let count=0;
      for (let b=S;;b=(b-1)&S) {
        if (!(out[x|b]&S)) ++count;
        if (!b) break;
      }
      if (count!==1) good=false;
    }
    if (!good) continue;
    assert(new Set(out).size === 8, "outmap bijection");
    const signedSum=out.reduce((s,row,x)=>s+((pop(x)&1)?-1:1)*(2*pop(row)-3),0);
    assert(Math.abs(signedSum)<=12,"binomial signed cap");
    maxAbsoluteSignedSum=Math.max(maxAbsoluteSignedSum,Math.abs(signedSum));
    ++actual;
  }
  return {orientations:4096,uniqueSinkOrientations:actual,maxAbsoluteSignedSum};
}
function tensorSeed(seedOut) {
  const n=16, size=1<<n, out=new Uint16Array(size);
  const seed=Array.from(seedOut,(v,x)=>v^((pop(x)&1)?15:0));
  for (let v=0;v<size;++v) {
    const blocks=[v&15,(v>>>4)&15,(v>>>8)&15,v>>>12];
    const outer=blocks.reduce((s,b,i)=>s|((pop(b)%2)<<i),0);
    const kept=blocks.reduce((s,b,i)=>s|((seed[b]^((seed[outer]&(1<<i))?0:15))<<(4*i)),0);
    assert(pop(kept)===10,"product regularity");
    out[v]=kept^((pop(v)&1)?size-1:0);
  }
  return out;
}
function localStats(n,out) {
  const size=out.length, parity=new Uint8Array(size);
  for (let v=1;v<size;++v) parity[v]=1-parity[v&(v-1)];
  const bin={};
  let totalChar4=0;
  for (let d=2;d<=4;++d) {
    let faces=0,nonuniformCharacter=0;
    const sinkHistogram={};
    for (let S=1;S<size;++S) {
      if (pop(S)!==d) continue;
      const outside=(size-1)^S, offsets=[];
      for (let v=S;;v=(v-1)&S) {offsets.push(v);if(!v)break;}
      for (let x=outside;;x=(x-1)&outside) {
        let sinks=0, signed=0;
        for (const h of offsets) {
          const bits=out[x|h]&S;
          if (!bits) ++sinks;
          signed+=1-2*parity[bits];
        }
        if (signed) ++nonuniformCharacter;
        if (d===4) totalChar4+=signed;
        sinkHistogram[sinks]=(sinkHistogram[sinks]??0)+1;
        ++faces;
        if (!x) break;
      }
    }
    bin[d]={faces,sinkHistogram,nonuniformCharacter};
  }
  assert(bin[2].sinkHistogram[1]===bin[2].faces,"all two-faces");
  assert(12*totalChar4===-n*(n-1)*size,"fourth moment integer sum");
  assert(bin[4].nonuniformCharacter*(n-2)*(n-3)>=2*bin[4].faces,"four-face defects");
  const fail3=bin[3].faces-(bin[3].sinkHistogram[1]??0);
  const fail4=bin[4].faces-(bin[4].sinkHistogram[1]??0);
  assert((8*fail3*bin[4].faces+fail4*bin[3].faces)*(n-2)*(n-3)>=2*bin[3].faces*bin[4].faces,
         "three or four-dimensional sink failures");
  return {dimension:n,local:bin,totalFourthCharacterSum:totalChar4};
}
const seed=signs(4,0xe7dbe77e);
const examples=[localStats(4,seed),localStats(16,tensorSeed(seed))];
console.log(JSON.stringify({three:verifyQ3(),regularExamples:examples},null,2));
