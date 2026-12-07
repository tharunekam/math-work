import assert from 'node:assert/strict';
import {periodDivisor} from './powers-arithmetic.mjs';

function gcd(a,b){
  while(b)[a,b]=[b,a%b];
  return a;
}
let a=0n,b=1n;
for(let t=0;t<=2048;t++){
  assert.equal(periodDivisor(t),gcd(a,b-1n));
  [a,b]=[b,a+b];
}
console.log('All 2049 direct gcds matched the determinant and Cassini formulas.');
