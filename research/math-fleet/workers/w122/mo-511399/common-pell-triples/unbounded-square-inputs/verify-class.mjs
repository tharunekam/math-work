import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span,squareRoot} from '../five-mark-1-2-53/split-descent.mjs';
import {verifySat,heightBits} from '../four-input-149-187-211/rank-three-saturation.mjs';
import {prove} from '../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs';

const isqrt=squareRoot;
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}
function rat(n,d){const g=gcd(n,d);return[n/g,d/g];}
function divisorOrigins(base,cert){
 const rr=base.roots.map(BigInt),g=gcd(rr[1]-rr[0],rr[2]-rr[0]);
 const p=(rr[1]-rr[0])/g,q=(rr[2]-rr[0])/g,out=new Map(),counts=[];
 for(let i=0;i<base.dest.length;i++){
  const point=base.dest[i],[n,d]=point.z.map(BigInt);let ds=[1n],prod=1n,prev=1n;
  for(const [ss,e] of cert[i]){
   const s=BigInt(ss);if(s<=prev||e<1||!Number.isInteger(e))throw Error('factor order');prev=s;
   for(let m=2n;m*m<=s;m++)if(s%m===0n)throw Error('composite factor');
   const old=ds.slice();let pp=1n;for(let j=1;j<=e;j++){pp*=s;for(const v of old)ds.push(v*pp);}prod*=pp;
  }
  if(prod!==n*(n-p*d))throw Error('factor product');counts.push(ds.length);
  for(const D of ds){
   const top=n-D;if(top<=0n||top%(p*d))continue;const j=top/(p*d);if(j<2n||j*q*d>=n)continue;
   const b=j*(n-p*d),t=n-q*d*j,c=j*(n-q*d);if(b%D||c%t)continue;
   const v=b/D,w=c/t,y=isqrt(j*v*w);if(y*y!==j*v*w)continue;
   const x=gcd(j-1n,gcd(v-1n,w-1n)),abc=[(j-1n)/x,(v-1n)/x,(w-1n)/x],origin=rat(n,d*j),[h,k]=origin,M=g**3n*h*(h-p*k)*(h-q*k)*k;
   if(isqrt(M)**2n!==M)throw Error('twist');const key=abc.join('/');
   if(!out.has(key))out.set(key,{abc:abc.map(String),origin:origin.map(String),marks:[]});
   out.get(key).marks.push({x:String(x),y:String(y),word:point.word,coset:point.coset});
  }
 }
 const accepted=[...out.values()];for(const m of accepted)m.marks.sort((a,b)=>BigInt(a.x)<BigInt(b.x)?-1:1);
 accepted.sort((a,b)=>a.abc.join('/').localeCompare(b.abc.join('/'),'en'));
 return {counts,accepted};
}


const c=JSON.parse(readFileSync(new URL('./class-1-161-1680.json',import.meta.url)));
const [A,B,C]=c.src.map(BigInt),roots=c.field.roots.map(BigInt),[zero,p,q]=roots;
assert.deepEqual(roots,[0n,C*(B-A),B*(C-A)]);
assert.deepEqual([p,q,q-p],[2n**9n*3n*5n**2n*7n,7n*23n**2n*73n,7n**2n*31n]);
assert.deepEqual(c.primes,[2,3,5,7,23,31,73]);
assert.equal(selmer(c).rankBound,3);
const labels=[-1n,...c.primes.map(BigInt)];
assert.equal(span([0n,p,...c.field.gs.map(r=>BigInt(r[0]))].map(n=>globalClass(n,1n,roots,labels))).size,32);
assert.deepEqual(heightBits(c),c.bits);
const upper=c.upperMilli.map(BigInt),d=BigInt(c.minDen);
assert.equal(d,7n);
assert((q*(q-p)**2n)**d*1000n**96n>(2n**18n)**d*2719n**96n);
c.bits.forEach((b,i)=>assert(BigInt(b)*693148n<512000n*upper[i]));
assert(4n*upper.reduce((a,b)=>a*b,1n)*d**3n<BigInt(c.index+1)**2n*1000000000n);
assert.deepEqual(verifySat(c),c.finite);
assert.equal(c.finite.counts.map(r=>BigInt(r[1])).reduce(gcd),4n);
const order=c.finite.counts.find(r=>r[0]===11)[1],trace=12-order;
assert.equal(((trace*trace-44)%3+3)%3,2);
for(const t of [p*q,q*(q-p)])assert(isqrt(t)**2n!==t);
const all=prove(c.field,2);
assert.deepEqual(all,c.all);
const replay=divisorOrigins(all,c.divisorFactors);
assert.deepEqual(replay.counts,c.divisorCounts);
const expected=structuredClone(all.origins.accepted);
for (const model of expected) model.marks.sort((a,b)=>Number(BigInt(a.x)-BigInt(b.x)));
assert.deepEqual(replay.accepted,expected);
assert.deepEqual(all.origins.accepted.map(v=>v.abc),[c.src]);
assert.deepEqual(expected[0].marks.map(v=>v.x),['1','3','17','120']);
console.log('Verified the unique primitive model, its four positive inputs,',all.origins.tests,'origin tests and',replay.counts.reduce((a,b)=>a+b),'divisors.');
