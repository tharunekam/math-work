'use strict';
// Independent BigInt replay of the exact prime and divisor certificates.
// Node built-ins only; optional gzip/base64 input via .b64.
const fs=require('fs'), zlib=require('zlib'), assert=require('assert');
const filename=process.argv[2]||'two-adic-profiles.json.gz.b64';
const raw=filename.endsWith('.b64')?zlib.gunzipSync(Buffer.from(fs.readFileSync(filename,'utf8'),'base64')):fs.readFileSync(filename);
const obj=JSON.parse(raw.toString());
function gcd(a,b){if(a<0n)a=-a;while(b){let r=a%b;a=b;b=r;}return a;}
function powmod(a,e,m){let r=1n;for(;e;e>>=1n,a=a*a%m)if(e&1n)r=r*a%m;return r;}
function primeFactors(f){return Object.entries(f).map(([p,e])=>[BigInt(p),e]);}
function mulFactors(f){return f.reduce((a,[p,e])=>a*p**BigInt(e),1n);}
const checked=new Set();
function prove(p){const key=p.toString();if(checked.has(key))return;const row=obj.certificates[key];assert(row);const f=primeFactors(row.f),a=BigInt(row.a);if(p===2n){assert(a===1n && !f.length);}else{assert(p>2n && a>1n && a<p);assert(f.length&&f.every(([r,e])=>r>=2n&&r<p&&Number.isInteger(e)&&e>=1));assert(mulFactors(f)===p-1n);for(const [r] of f)prove(r);assert(powmod(a,p-1n,p)===1n);for(const [r] of f)assert(gcd(powmod(a,(p-1n)/r,p)-1n,p)===1n);}checked.add(key);}
function divisors(f){let ds=[1n];for(const [p,e] of f){const old=ds;ds=[];for(let j=0;j<=e;j++)for(const d of old)ds.push(d*p**BigInt(j));}return ds;}
function v2(n){assert(n>0n);let j=0;while(n%2n===0n){j++;n/=2n;}return j;}
assert(!obj.skipped.length);
let hExpected=8, total=0;
for(const row of obj.profiles){const h=row.h;assert(h===hExpected);hExpected+=2;const q=1n<<BigInt(h),M=2n*q-1n,S=q*q-q+1n,C=Math.floor((h+2)/2),f=primeFactors(row.factorization);assert(mulFactors(f)===M);for(const [p] of f)prove(p);let count=0, pairs=[];for(const v of divisors(f.map(([p])=>[p,1]))){const reduced=f.map(([p,e])=>[p,e-(v%p===0n?1:0)]);for(const U of divisors(reduced)){const W=M/v/U;if(U>W)continue;count++;assert(v*U*W===M);const sum=U+W;if(sum%6n)continue;const j=v2(sum)-1,V=1n<<BigInt(j),w=sum/(6n*V),c=h-2*j;assert(w%2n===1n && sum===6n*V*w);if(c<2||c>C)continue;assert((h+c)%2===0);const A=1n<<BigInt((h+c)/2),a=v*w*U,b=v*w*W;if(!(a>0n&&a<=b&&b<A))continue;const s=q*q/A*a,t=q*q/A*b;if(!(s>0n&&s<=t&&t<S))continue;assert((2n*(q+1n)*s*t+s+t)%S===0n);assert(gcd(2n*(q+1n)*s+1n,S)===1n);pairs.push([s.toString(),t.toString(),c]);}}assert(count===row.divisor_pairs);assert(pairs.length===0&&row.pairs.length===0);total+=count;}
assert(hExpected===130);assert(checked.size===Object.keys(obj.certificates).length);
console.log(JSON.stringify({profiles:obj.profiles.length,verified_primes:checked.size,divisor_pairs:total,nonsharp_pairs:0}));
