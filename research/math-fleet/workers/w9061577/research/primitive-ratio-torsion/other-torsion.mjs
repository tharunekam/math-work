#!/usr/bin/env node
import assert from 'node:assert/strict';
const N = 210768n;
const abs = x => x < 0n ? -x : x;
const gcd = (a,b) => b ? gcd(b,a%b) : abs(a);
function valuation(a,p) {
  assert.notEqual(a,0n);
  let n = 0;
  while (a%p === 0n) { n++; a/=p; }
  return n;
}
const counts3 = {};
let slopes = 0;
for(let v=1n; v<=501n; v+=2n) for(let u=1n; u<=v; u+=2n) {
  if (gcd(u,v)!==1n) continue;
  const A=u**3n+v**3n,B=u+v,B3=B**3n;
  const top=-110592n*A*B3, bottom=(4n*A-4n*B3-27n*A*N*N)**2n-432n*A*B3*N*N;
  const v2=valuation(top,2n)-valuation(bottom,2n);
  const v3=valuation(top,3n)-valuation(bottom,3n);
  assert.equal(v2,8+2*valuation(B,2n));
  const e=valuation(u*v,3n);
  const predicted=B%3n===0n ? 2*valuation(B,3n)+2 : e===0 ? 1 : e===1 ? -1 : -2;
  assert.equal(v3,predicted);
  counts3[v3]=(counts3[v3]??0)+1;slopes++;
}
const f3=[];
for(let a=1;a<=2;a++) for(let b=0;b<=2;b++) {
  let n=1;
  for(let x=0;x<3;x++) for(let y=0;y<3;y++) if((y*y-x*x*x-a*x-b)%3===0)n++;
  assert([1,4,7].includes(n));f3.push({a,b,n});
}
console.log(JSON.stringify({slopes,v3Counts:counts3,goodJZeroAtThree:f3},null,2));
