"use strict";

const assert = require("node:assert/strict");
const N = 16889935468n;
const scalar = n => [BigInt(n),0n,0n];
const add = (a,b) => a.map((x,i)=>x+b[i]);
const mulScalar = (a,n) => a.map(x=>x*n);
const sub = (a,b) => add(a,mulScalar(b,-1n));
const pi = [0n,1n,0n];

function ring(relation, prime) {
  function mul(a,b) {
    const c=Array(5).fill(0n);
    for(let i=0;i<3;i++) for(let j=0;j<3;j++) c[i+j]+=a[i]*b[j];
    for(let d=4;d>=3;d--) for(let j=0;j<3;j++) c[d-3+j]+=c[d]*relation[j];
    return c.slice(0,3);
  }
  function pow(a,n) {let b=scalar(1);for(let i=0;i<n;i++)b=mul(b,a);return b;}
  function leading(a) {
    let val=Infinity,res=0;
    for(let i=0;i<3;i++) {
      let x=a[i], v=i;
      if(x===0n)continue;
      while(x%prime===0n){x/=prime;v+=3;}
      if(v<val){val=v;res=Number((x%prime+prime)%prime);}
    }
    return [val,res];
  }
  function classes(depth) {
    let a=[scalar(0)], place=scalar(1);
    for(let i=0;i<depth;i++) {
      const next=[];
      for(const x of a)for(let d=0n;d<prime;d++)next.push(add(x,mulScalar(place,d)));
      a=next;place=mul(place,pi);
    }
    return a;
  }
  return {mul,pow,leading,classes};
}
function coefficient(R,a,h) {
  return mulScalar(R.mul(R.pow(a,2),R.pow(sub(a,scalar(h)),3)),-BigInt(h));
}

// At 3, pi=a-1 and 3/pi^3 reduces to 1. Thus the leading residue is
// just the rational unit of the unique term attaining the least valuation.
const F3=ring([N-1n,-3n,-3n],3n);
function volume(D,shift) {
  const depth=6, residues=F3.classes(depth), denominator=3**depth;
  const factor=F3.pow(pi,shift);
  const bins={};
  let numerator=denominator/3; // nonintegral formal disk
  for(const x of residues) {
    const [raw,res]=F3.leading(add(F3.mul(factor,F3.pow(x,3)),D));
    const v=raw-shift;
    assert.ok(v>=0 && v<depth);
    const key=v+"/"+res;
    bins[key]=(bins[key]||0)+1;
    if(v%2===0 && res===1)numerator+=2*3**(v/2);
  }
  assert.ok(numerator%denominator===0);
  return {depth,classes:denominator,bins,volume:numerator/denominator};
}

// At 2, pi^3=2 and a=u*pi^2. The odd cube root u is found mod 4096.
const F2=ring([2n,0n,0n],2n);
let u=1n;while((u**3n-N/4n)%4096n!==0n)u+=2n;
const a2=mulScalar(F2.pow(pi,2),u);
const odd=F2.classes(7).filter(z=>F2.leading(z)[0]===0);
function dyadic(D) {
  const [v]=F2.leading(D);
  assert.ok(v%2===0 && v<=16);
  const factor=F2.pow(pi,v);
  const hits=odd.filter(z=>F2.leading(sub(D,F2.mul(factor,F2.pow(z,2))))[0]>=v+7).length;
  assert.equal(hits,0);
  return {valuation:v,unit_classes:odd.length,root_classes_mod_pi7:hits};
}
const results=[];
for(const h of [57,868]) {
  const D3=coefficient(F3,add(pi,scalar(1)),h);
  const src=volume(D3,0),dual=volume(mulScalar(D3,-27n),12);
  const local=9*dual.volume/src.volume;
  const D2=coefficient(F2,a2,h);
  const dyad=[dyadic(D2),dyadic(mulScalar(D2,-3n))];
  assert.deepEqual([src.volume,dual.volume,local],h===57?[1,1,9]:[3,1,3]);
  results.push({h,at3:{source:src,scaled_dual:dual,ratio:local},at2:dyad,global_ratio:local/3});
}
console.log(JSON.stringify(results,null,2));
