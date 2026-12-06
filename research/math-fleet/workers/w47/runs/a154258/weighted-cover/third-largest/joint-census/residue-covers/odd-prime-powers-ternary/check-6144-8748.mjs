import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {certifyHints} from './powers-arithmetic.mjs';
import {certifyEllipticPrime} from './AtkinMorain.mjs';
const d=JSON.parse(readFileSync(new URL('fixed-6144-8748.json',import.meta.url),'utf8')),terminal=certifyHints(d.terminal);
function fib(n,m=0n){let a=0n,b=1n;const red=x=>m?(x%m+m)%m:x;for(const bit of n.toString(2)){const x=red(a*(2n*b-a)),y=red(a*a+b*b);if(bit==='1'){a=y;b=red(x+y);}else{a=x;b=y;}}return [a,b];}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function periodProduct(t){const [a,b]=fib(t);return gcd(a,b-1n);}
for(const [ss,rec] of Object.entries(d.periods)){const t=BigInt(ss);let g=periodProduct(t);for(const q of [2n,3n]){const l=periodProduct(t/q);let u;while((u=gcd(g,l))!==1n)g/=u;}
 assert.equal(g.toString(),rec.primitive);const ps=rec.primes.map(BigInt);assert.equal(new Set(rec.primes).size,ps.length);assert.equal(ps.reduce((a,b)=>a*b,1n),g);
 for(const p of ps){assert(certifyEllipticPrime(p,rec.certificates[String(p)],terminal));assert.deepEqual(fib(t,p),[0n,1n]);for(const q of [2n,3n])assert.notDeepEqual(fib(t/q,p),[0n,1n]);}
 console.log('true period',ss,'complete certified characteristic count',ps.length);}
