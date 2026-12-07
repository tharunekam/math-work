import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span,squareRoot} from '../five-mark-1-2-53/split-descent.mjs';
import {verifySat,heightBits} from '../four-input-149-187-211/rank-three-saturation.mjs';
import {prove} from '../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs';

const isqrt=squareRoot;
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}
function rat(n,d){const g=gcd(n,d);return[n/g,d/g];}
function lcm(a,b){return a/gcd(a,b)*b;}
function divisorOrigins(base,cert){
 const [zero,p,q]=base.roots.map(BigInt),out=new Map(),counts=[];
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
   const x=gcd(j-1n,gcd(v-1n,w-1n)),abc=[(j-1n)/x,(v-1n)/x,(w-1n)/x],origin=rat(n,d*j),[h,k]=origin,M=h*(h-p*k)*(h-q*k)*k;
   if(isqrt(M)**2n!==M)throw Error('twist');const key=abc.join('/');
   if(!out.has(key))out.set(key,{abc:abc.map(String),origin:origin.map(String),marks:[]});
   out.get(key).marks.push({x:String(x),y:String(y),word:point.word,coset:point.coset});
  }
 }
 const accepted=[...out.values()];for(const m of accepted)m.marks.sort((a,b)=>BigInt(a.x)<BigInt(b.x)?-1:1);
 accepted.sort((a,b)=>a.abc.join('/').localeCompare(b.abc.join('/'),'en'));
 return {counts,accepted};
}

function checkHeight(c){
 const p=BigInt(c.p),q=BigInt(c.q);assert.equal(gcd(p,q),1n);
 const depths=new Map();
 for(let n of [p,q,q-p]){
  for(const prime of c.primes){
   const v=BigInt(prime);let s=0n;
   while(n%v===0n){s++;n/=v;}
   if(s){assert(!depths.has(v));depths.set(v,s);}
  }
  assert.equal(n,1n);
 }
 let scale=6n;
 for(const [v,s] of depths)if(v!==2n)scale=lcm(scale,4n*s);
 let numerator=q**(scale/6n)*(q-p)**(scale/3n);
 let denominator=2n**(BigInt(c.s2)*scale/3n);assert.equal(depths.get(2n),BigInt(c.s2));
 for(const [v,s] of depths){
  if(v===2n)continue;
  const next=t=>2n*t<2n*(s-t)?2n*t:2n*(s-t);
  let max=0n;
  for(let t=0n;t<=s;t++){const w=next(next(t)),z=w*(2n*s-w);if(z>max)max=z;}
  denominator*=v**(max*scale/(4n*s));
 }
 const d=BigInt(c.minDen),k=16n*scale;
 assert(numerator**d*1000n**k>denominator**d*2719n**k);
 assert.deepEqual(heightBits(c),c.bits);
 const upper=c.upperMilli.map(BigInt);
 c.bits.forEach((b,i)=>assert(BigInt(b)*693148n<512000n*upper[i]));
 assert(4n*upper.reduce((a,b)=>a*b,1n)*d**3n<BigInt(c.index+1)**2n*1000000000n);
}
const names=['1-11-9890','1-14-11999','1-15-1162','7-8-28799','1-12-809101','3-7-236134'];
for(const name of names){
 const c=JSON.parse(readFileSync(new URL('./class-'+name+'.json',import.meta.url),'utf8'));
 const [A,B,C]=c.src.map(BigInt),roots=c.field.roots.map(BigInt),[zero,p,q]=roots;
 assert.deepEqual(roots,[0n,C*(B-A),B*(C-A)]);
 assert.equal(selmer(c).rankBound,3);
 const labels=[-1n,...c.primes.map(BigInt)];
 assert.equal(span([0n,p,...c.field.gs.map(r=>BigInt(r[0]))].map(n=>globalClass(n,1n,roots,labels))).size,32);
 checkHeight(c);
 assert.deepEqual(verifySat(c),c.finite);
 assert.equal(c.finite.counts.map(r=>BigInt(r[1])).reduce(gcd),4n);
 const order=c.finite.counts.find(r=>r[0]===c.frob)[1],trace=c.frob+1-order;
 assert.equal(((trace*trace-4*c.frob)%3+3)%3,2);
 for(const v of [p*q,q*(q-p)])assert(isqrt(v)**2n!==v);
 const result=prove(c.field,2,base=>divisorOrigins(base,c.divisorFactors));
 assert.deepEqual(result,c.all);
 assert.deepEqual(result.origins.accepted.filter(m=>m.marks.length>=2).map(m=>m.abc),[c.src]);
 console.log(name,'verified',result.dest.length,'destinations',result.origins.accepted.length,'primitive models');
}
