'use strict';
function assert(value, detail) { if (!value) throw Error(detail); }
function stageModulus(rank) {
  let k=1, modulus=1;
  while (((k+1)*modulus)**2<=rank) { k++; modulus*=k; }
  return modulus;
}
function tags(row) {
  const out=[];
  let previous=0, counts=new Map();
  for(let i=0;i<row.length;i++){
    const modulus=stageModulus(i+1);
    if(modulus!==previous){ counts=new Map(); previous=modulus; }
    const r=Number(row[i]%BigInt(modulus));
    const count=counts.get(r)||0;
    out.push(count%2); counts.set(r,count+1);
  }
  return out;
}
function b3(row) {
  const sums=new Set();
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
    const v=row[i]+row[j]+row[k];
    if(sums.has(v))return false;
    sums.add(v);
  }
  return true;
}
const witness=[0,1,4,26,38,83,126,300,393].map(BigInt);
assert(b3(witness),'input witness');
for(let mask=0;mask<2**witness.length;mask++){
  const row=witness.map((x,i)=>4n*x+BigInt((mask>>i)&1));
  assert(b3(row),'tagged collision');
  assert(row.every((x,i)=>i===0||row[i-1]<x),'increasing output');
}

// Test the residue-polynomial identity directly, including stage boundaries.
// This check needs no trigonometric or floating point comparisons.
const n=4096;
const row=Array.from({length:n},(_,i)=>BigInt(27720*i+(i%7)));
const flags=tags(row);
let checked=0, largestImbalance=0;
for(const q of [2,3,4,6,8,12,24]){
  let stage=0, expected=[], actual=[], counts=new Map();
  for(let i=0;i<n;i++){
    const modulus=stageModulus(i+1);
    if(modulus!==stage){ expected=Array(q).fill(0); actual=Array(q).fill(0); counts=new Map(); stage=modulus; }
    if(modulus%q!==0)continue;
    const r=Number(row[i]%BigInt(modulus));
    const balance=(counts.get(r)||0)+(flags[i]?-1:1);
    counts.set(r,balance);
    assert(Math.abs(balance)<=1,'stage residue imbalance');
    largestImbalance=Math.max(largestImbalance,Math.abs(balance));
    const old=Number((4n*row[i])%BigInt(q)), next=(old+1)%q;
    actual[(old+flags[i])%q]+=2;
    actual[old]--; actual[next]--;
    expected[old]+=flags[i]?-1:1;
    expected[next]+=flags[i]?1:-1;
    assert(actual.every((x,j)=>x===expected[j]),'cyclic signed coefficient identity');
    assert(actual.reduce((acc,x)=>acc+Math.abs(x),0)<=2*modulus,'finite Fourier error');
    checked++;
  }
}
console.log(JSON.stringify({allTaggings:2**witness.length,witnessLength:witness.length,
  rowsInStageCheck:n,verifiedPrefixModulusPairs:checked,largestImbalance},null,2));