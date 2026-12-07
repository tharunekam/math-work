import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';
function regenerateTenSource(firstMask,lastMask) {
 const primes=[2,3,5,7,11,13,17,19,23,29],bound=289478389760,groups=Array.from({length:1024},()=>[]);
 function generate(i,n,mask) {
  if(i===primes.length){groups[mask].push(n);return;}
  generate(i+1,n,mask);
  const p=primes[i];
  while(n<=Math.floor(bound/p)){n*=p;generate(i+1,n,mask|(1<<i));}
 }
 generate(0,1,0);
 const modulus=1<<21,keys=new Float64Array(modulus),indexMask=modulus-1;
 function hash(x){const low=x>>>0,high=Math.floor(x/4294967296)>>>0;let h=Math.imul(low^high,0x85ebca6b);h^=h>>>13;h=Math.imul(h,0xc2b2ae35);return (h^(h>>>16))&indexMask;}
 for(const values of groups){values.sort((a,b)=>a-b);for(const n of values){let p=hash(n);while(keys[p]&&keys[p]!==n)p=(p+1)&indexMask;keys[p]=n;}}
 function contains(n){let p=hash(n);while(keys[p]&&keys[p]!==n)p=(p+1)&indexMask;return keys[p]===n;}
 const allowedCache=new Map();
 function allowed(mask){if(allowedCache.has(mask))return allowedCache.get(mask);const table=new Uint8Array(16384);for(let m=mask;;m=(m-1)&mask){for(const n of groups[m])table[n&16383]=1;if(m===0)break;}allowedCache.set(mask,table);return table;}
 const results=[];let tested=0,filtered=0;
 for(let cm=firstMask;cm<lastMask;cm++) {
  const cs=groups[cm],complement=1023^cm;
  for(let bm=complement;;bm=(bm-1)&complement){
   const bs=groups[bm],possible=allowed(complement^bm);let low=0,high=0;
   for(const c of cs){
    while(low<bs.length && 2*bs[low]<c)low++;
    if(high<low)high=low;
    while(high<bs.length && bs[high]<c)high++;
    tested+=high-low;
    for(let j=low;j<high;j++){
     const b=bs[j],a=c-b;
     if(!possible[a&16383])continue;
     filtered++;
     if(contains(a))results.push([a,b]);
    }
   }
   if(bm===0)break;
  }
 }
 return {firstMask,lastMask,tested,filtered,results};
}
const parts=[0,64,128,512,1024];
let tested=0;
const triples=[];
for(let i=0;i<parts.length-1;i++) {
    const result=regenerateTenSource(parts[i],parts[i+1]);
    tested+=result.tested;
    triples.push(...result.results);
}
triples.sort((u,v)=>u[0]-v[0] || u[1]-v[1]);
assert.equal(triples.length,20015);
assert.equal(new Set(triples.map(p=>p.join(','))).size,20015);
const text=triples.map(r=>r.join(' ')).join('\n')+'\n';
const raw=gunzipSync(Buffer.from(fs.readFileSync(new URL('./ten-prime-source.tsv.gz.b64',import.meta.url),'utf8'),'base64'));
assert.equal(text,raw.toString('ascii'));
const digest=createHash('sha256').update(text).digest('hex');
assert.equal(digest,'49fa679a64af81a8179d199a9ed56f4f23b23b0485ce1247f756c130b87dc9ef');
assert.equal(tested,479366376);
console.log(JSON.stringify({verdict:'source matches',rows:triples.length,bytes:text.length,tested,sha256:digest}));
