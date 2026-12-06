import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync(new URL('twist-signs.json',import.meta.url),'utf8'));
const A=data.shapes.map(s=>data.oddPrimes.map(p=>Number(s.primes.includes(p))));
const L=data.oddPrimes.reduce((v,p)=>v*BigInt(p+1),1n);
let T=0n;
for(let u=1;u<2**A.length;u++){
 let denom=1n;for(const [j,p] of data.oddPrimes.entries()){
  let bit=0;for(let i=0;i<A.length;i++)bit^=((u>>i)&1)*A[i][j];
  if(bit)denom*=BigInt(p+1);
 }
 assert.ok(denom>1n);assert.equal(L%denom,0n);T+=L/denom;
}
assert.equal(T,26607771155383176005335840231317471042292750031719437756048941278136896n);assert.equal(L,59275785350888056352196967682183194557697875064368163203317760000000000000n);
assert.ok(T*1000000n<449n*L);assert.ok(T*2049n<L);
console.log(JSON.stringify({nonzeroVectors:2047,numerator:String(T),denominator:String(L),simultaneousLowerBound:'1/2049'}));
