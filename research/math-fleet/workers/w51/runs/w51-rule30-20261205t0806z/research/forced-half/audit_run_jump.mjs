import assert from 'node:assert/strict';

const tick = n => (n >> 1n) ^ (n | (2n*n+1n));
const bit = d => d%2===0 ? 1n : 0n;
const high = (d,q) => q ^ ((2n*q+bit(d)) | (4n*q+3n*bit(d)));
const base = d => (((d%2===0 ? 5n : 1n) << BigInt(d))-2n)/3n;
const lift = (d,q) => (q << BigInt(d+1))+base(d);
const burst = (d,q) => { for (let j=d;j>=0;j--) q=high(j,q); return q; };
const first = (x,y) => { let v=x^y,j=0; assert(v>0n); while(!(v&1n)){v>>=1n;j++;} return j; };
let runs=0,physical_updates=0,pairs=0;
for(let d=0;d<=80;d++){
  for(let i=0;i<=512;i++){
    const q=BigInt(i); let n=lift(d,q);
    for(let k=d;k>=0;k--){n=tick(n);physical_updates++;}
    assert.equal(n,burst(d,q));runs++;
  }
  for(let j=0;j<=80;j++)for(let i=0;i<5;i++){
    const x=BigInt(7*i+1)**3n,y=x^(BigInt(2*i+1)<<BigInt(j));
    assert.equal(first(burst(d,x),burst(d,y)),j);pairs++;
  }
}
console.log(JSON.stringify({runs,physical_updates,pairs},null,2));
