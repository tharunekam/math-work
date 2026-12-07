import assert from "node:assert/strict";
const T=k=>7+9*Math.floor(k/2);
const maxK=128, maxT=T(maxK), width=maxK+maxT+4, mask=(1n<<BigInt(width))-1n;
let a=0n;const counts=Array(maxK/2).fill(0), times=Array(maxK/2).fill(-1), first=Array(maxK/2).fill(-1);
for(let i=0;i<width;i+=2)a|=1n<<BigInt(i);
for(let t=0;t<=maxT;t++){
  for(let k=2;k<=maxK;k+=2)if(t<=T(k)){
    const black=Number((a>>BigInt(k-1))&1n), j=k/2-1;
    if(t===T(k)) assert.equal(black,0);
    if(black){counts[j]++;times[j]=t;if(first[j]===-1)first[j]=t;}
  }
  a=(((a<<1n)|BigInt(t===0))^(a|(a>>1n)))&mask;
}
for(let k=2;k<=maxK;k+=2)assert.equal(first[k/2-1],k);
console.log(JSON.stringify({maximum_even_distance:maxK,alpha:counts,first,last:times},null,2));
