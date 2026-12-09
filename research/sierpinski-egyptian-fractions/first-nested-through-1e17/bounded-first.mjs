import {readFileSync,writeFileSync} from 'node:fs';
import {gunzipSync,gzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';

function powmod(a,e,n) {
  let v=1n;
  for (a%=n;e>0n;e>>=1n,a=a*a%n) if (e&1n) v=v*a%n;
  return v;
}
function isPrime(n) {
  if (n>=2n**64n) throw Error('outside 64-bit deterministic range');
  if(n<2n) return false;
  if(n%2n===0n) return n===2n;
  let e=n-1n,h=0;
  while((e&1n)===0n){e>>=1n;++h;}
  for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
    if(a%n===0n) continue;
    let z=powmod(a,e,n);
    if(z===1n||z===n-1n) continue;
    for(let i=1;i<h&&z!==n-1n;i++) z=z*z%n;
    if(z!==n-1n) return false;
  }
  return true;
}

function gcdBig(a,b){while(b){const r=a%b;a=b;b=r;}return a<0n?-a:a;}
function absBig(n){return n<0n?-n:n;}
function rho(n) {
 for(const small of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n])if(n%small===0n)return small;
 for(let c=1n;;++c){
  let y=2n,x=0n,ys=0n,g=1n,r=1;
  const f=v=>(v*v+c)%n;
  while(g===1n&&r<=1048576){
   x=y;for(let j=0;j<r;j++)y=f(y);
   for(let k=0;k<r&&g===1n;k+=64){
    ys=y;let prod=1n;
    for(let j=0;j<Math.min(64,r-k);j++){y=f(y);prod=prod*absBig(x-y)%n}
    g=gcdBig(prod,n);
   }
   r*=2;
  }
  if(g===n){for(let j=0;j<1048576&&g===n;j++){ys=f(ys);const z=gcdBig(absBig(x-ys),n);if(z!==1n)g=z;}}
  if(g>1n&&g<n)return g;
 }
}

function boundedFirstOffsets(indices, limit, trial=997) {
 const sieve=new Uint8Array(trial+1),primes=[];
 for(let i=2;i<=trial;i++)if(!sieve[i]){primes.push(BigInt(i));if(i*i<=trial)for(let t=i*i;t<=trial;t+=i)sieve[t]=1;}
 const witnesses=[], gains=[];let remaining=Array.from(indices);
 for(let F=4;F<=limit && remaining.length;F+=5){
   const m=BigInt(F),left=[],count=remaining.length;
   for(const k of remaining){
     const p=278460n*BigInt(k)+1n, x=(p+m)/5n;
     let rem=x, hit=null, map=new Map([[1,1n]]);
     function factor(q){
       const r=Number(q%m);
       for(const [v,d] of Array.from(map)){
         const j=v*r%F,Q=d*q;
         if(j===F-1){hit=Q;return}
         if(!map.has(j))map.set(j,Q);
       }
     }
     for(const q of primes){if(hit||q*q>rem)break;while(rem%q===0n&&!hit){rem/=q;factor(q)}}
     if(!hit&&rem>1n)factor(rem);
     if(!hit){left.push(k);continue}
     const q=hit,v=x/q,s=(q+1n)/m,d=5n*s*v-1n;
     if(x%q!==0n||(q+1n)%m!==0n||d<=0n||(s*p+1n)!==q*d||d+1n!==5n*s*v||5n*x-p!==m)throw Error('bad witness');
     witnesses.push([k,F,String(q)]);
   }
   remaining=left;
   if(count>left.length)gains.push([F,count-left.length,left.length]);
 }
 return {gains,witnesses,remaining,trial,limit};
}
function exactGap(k,F) {
 const n=278460n*BigInt(k)+1n,m=BigInt(F),x=(n+m)/5n;
 const pieces=[];function factor(a){if(a===1n)return;if(isPrime(a)){pieces.push(a);return}const f=rho(a);factor(f);factor(a/f)}
 factor(x);pieces.sort((a,b)=>a<b?-1:a>b?1:0);
 const dp=new Map([[1,1n]]);
 for(const z of pieces){
   const r=Number(z%m);for(const [t,d] of [...dp]) {const j=t*r%F,q=d*z;
    if(j===F-1){if(x%q || (q+1n)%m)throw Error('bad divisor');return q.toString()}
    if(!dp.has(j))dp.set(j,q);
   }
 }
 return null;
}
function primeFactors(n) {
 const out=[];function split(a){if(a===1n)return;if(isPrime(a)){out.push(a);return}const z=rho(a);split(z);split(a/z);}
 split(n);out.sort((a,b)=>a<b?-1:a>b?1:0);
 const result=[];for(const q of out){if(result.length&&result.at(-1)[0]===q)result.at(-1)[1]++;else result.push([q,1]);}
 return result;
}
function certifyPrimes(proof,n) {
 const key=String(n);if(proof[key])return;
 if(n===2n){proof[key]={};return;}
 const fac=primeFactors(n-1n);for(const [q] of fac)certifyPrimes(proof,q);
 let a=2n;while(powmod(a,n-1n,n)!==1n||fac.some(([q])=>gcdBig(powmod(a,(n-1n)/q,n)-1n,n)!==1n))a++;
 proof[key]={base:String(a),factors:fac.map(([q,e])=>[String(q),e])};
}
const [old,prefix]=process.argv.slice(2);
if(!old||!prefix)throw Error('node bounded-first.mjs ../first-through-1e17.csv.gz bound');
const hash=x=>createHash('sha256').update(x).digest('hex'),history=gunzipSync(readFileSync(old));
if(hash(history)!=='7d784df4aaa06db11518f8825ead42702686371cdfe1acfc773a39c5409d4fda')throw Error('Unrecognized key register');
const keys=history.toString('ascii').trimEnd().split('\n').slice(1).map(r=>Number(r.split(',')[0]));
const initial=boundedFirstOffsets(keys,99),rows=initial.witnesses.slice(),exactHigh=[];
for(const k of initial.remaining){
 let hit;for(let F=4;F<=179;F+=5){const q=exactGap(k,F);if(q){hit=[k,F,q];break}}
 if(!hit)throw Error('Uncovered '+k);
 rows.push(hit);if(hit[1]>99)exactHigh.push(hit);
}
rows.sort((a,b)=>a[0]-b[0]);const counts={};let string='k,F,q\n';
const peaks=[];
for(let i=0;i<rows.length;i++){
 const [k,F,Q]=rows[i],q=BigInt(Q),p=278460n*BigInt(k)+1n,f=BigInt(F),x=(p+f)/5n;
 if(k!==keys[i]||F<4||F>179||F%5!==4||x%q!==0n||(q+1n)%f!==0n)throw Error('Invalid witness '+k);
 const s=(q+1n)/f,v=x/q,y=s*p*v,z=q*y;
 if(!(0n<x&&x<y&&y<z)||5n*x*y*z!==p*(x*y+x*z+y*z)) throw Error('Egyptian identity '+k);
 counts[F]=(counts[F]||0)+1;if(F===179)peaks.push([k,String(p),Q]);
 string+=k+','+F+','+Q+'\n';
}
if(peaks.length!==1||peaks[0][1]!=='8052743820581461')throw Error('Extremizer mismatch');
const data=Buffer.from(string,'ascii'),compressed=gzipSync(data,{level:9});
writeFileSync(prefix+'.csv.gz',compressed);
const neg=[],primes={};const p=BigInt(peaks[0][1]);
for(let F=4;F<179;F+=5){
 const x=(p+BigInt(F))/5n, factors=primeFactors(x);for(const [q] of factors)certifyPrimes(primes,q);
 let residues=new Set([1]);for(const [q,e] of factors)for(let j=0;j<e;j++){const m=Number(q%BigInt(F));for(const r of [...residues])residues.add(r*m%F);}
 if(residues.has(F-1))throw Error('Smaller exceptional offset at '+F);
 neg.push({F,x:String(x),prime_factors:factors.map(([q,e])=>[String(q),e]),reachable_residues:residues.size});
}
const report={total:rows.length,threshold:179,number_of_permitted_offsets:36,minimum_offset:4,criterion:'0<5x-p and a divides x and 5x-p divides a+1',peaks,upper_histogram:counts,above99_exact_minima:exactHigh.sort((a,b)=>a[0]-b[0]),prime_proofs:primes,negative_factors:neg,rowsSHA256:hash(data),rowsBytes:data.length,gzipSHA256:hash(compressed),gzipBytes:compressed.length};
writeFileSync(prefix+'.json',JSON.stringify(report,null,2)+'\n');console.log(JSON.stringify({total:rows.length,max:179,peaks,smaller_count:neg.length,certified_primes:Object.keys(primes).length,rowsSHA256:report.rowsSHA256,gzipBytes:report.gzipBytes}));
