// Four spatial words, least significant bit at front column zero.
// The loop visits only candidate snapshot times and updates all intervening rows.
// Independent base residues come from check-wrap.mjs.
import assert from 'node:assert/strict';
function scan(maxM,upperIndex=63,forcedResidues=null,period=33554432){
if(maxM>Number.MAX_SAFE_INTEGER-64 || upperIndex!==63)throw Error("unsupported bounds");
const residues=forcedResidues||[0,4,6291460,8388612,16777216,16777220,23068676,25165824];
const candidates=[];
for(let start=0;start<=maxM;start+=period)for(const r of residues)if(start+r<=maxM)candidates.push(start+r);
let t=0,w0=1,w1=0,w2=0,w3=0;const out=[],failedAt={}, rows=[];
for(const m of candidates){
  for(;t<m;t++){
    w3^=(w3<<1)|(w2>>>31)|(w3<<2)|(w2>>>30);
    w2^=(w2<<1)|(w1>>>31)|(w2<<2)|(w1>>>30);
    w1^=(w1<<1)|(w0>>>31)|(w1<<2)|(w0>>>30);
    w0^=(w0<<1)|(w0<<2);
  }
  let a=w0,b=w1,c=w2,d=w3,first=null;
  for(let i=0;i<=upperIndex;i++){
    const j=2*i+1,z=j<32?a:j<64?b:j<96?c:d;
    if((z>>>(j%32))&1){first=i;break}
    d^=(d<<1)|(c>>>31)|(d<<2)|(c>>>30);
    c^=(c<<1)|(b>>>31)|(c<<2)|(b>>>30);
    b^=(b<<1)|(a>>>31)|(b<<2)|(a>>>30);
    a^=(a<<1)|(a<<2);
  }
  rows.push([m,first]); if (first===null || first>=m) out.push(m);
  else {if(first<31)throw Error("contradicts residue screen at index "+first);failedAt[first]=(failedAt[first]||0)+1;}
}
return {maxM,maxCircumference:2*maxM,frontWidth:128,testThrough:upperIndex,examined:candidates.length,surviving:out,failureHistogram:failedAt,through34:rows.filter(([m,i])=>m<maxM&&(i===null||i>34)).map(([m])=>m), returnAt:[t,w0>>>0,w1>>>0,w2>>>0,w3>>>0],rows}
}
const result=scan(2**29);
assert.deepEqual(result.surviving,[0,4]);
assert.equal(result.through34.length,14);
assert.equal(result.returnAt[1],1);
assert.equal(result.returnAt[2],0);
assert.equal(result.returnAt[3]%64,0);
console.log(JSON.stringify(result,null,2));
