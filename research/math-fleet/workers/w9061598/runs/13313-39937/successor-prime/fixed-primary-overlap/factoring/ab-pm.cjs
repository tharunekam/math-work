'use strict';
function pminus(C,a,b1,b2){
const start=Date.now();const sieve=new Uint8Array(Math.ceil((b2+1)/2));for(let n=3;n*n<=b2;n+=2)if(!sieve[n>>1])for(let k=n*n;k<=b2;k+=2*n)sieve[k>>1]=1;
const gcd=(a,b)=>{while(b!==0n){let t=a%b;a=b;b=t}return a},pow=(a,e)=>{let t=1n;while(e){if(e%2)t=t*a%C;a=a*a%C;e=Math.floor(e/2)}return t};
let x=pow(a,13312),fac=[],n1=0,n2=0;function check(a){let h=gcd(a,C);if(h>1n&&h<C){fac.push(h.toString());return true}if(h===C){fac.push('whole-modulus');return true}return false}
for(let l=2;l<=b1;l+=(l===2?1:2)){if(l>2&&sieve[l>>1])continue;let k=l;while(k*l<=b1)k*=l;x=pow(x,k);n1++;if(n1%1000===0&&check((x+C-1n)%C))break}
if(!fac.length)check((x+C-1n)%C);const stage1ms=Date.now()-start;
if(!fac.length){let prev=0,cur=1n,acc=1n;const tab=new Map();for(let p=b1+1+(b1%2);p<=b2;p+=2){if(sieve[p>>1])continue;let delta=p-prev,h=tab.get(delta);if(h===undefined){h=pow(x,delta);tab.set(delta,h)}cur=cur*h%C;acc=acc*(cur-1n)%C;prev=p;n2++;if(n2%2048===0){if(check((acc+C)%C))break;acc=1n}}if(!fac.length)check((acc+C)%C)}
return {b1,b2,base:a.toString(),startingMultiplier:13312,numStage1Primes:n1,numStage2Primes:n2,stage1ms,millis:Date.now()-start,factors:fac}}
function pplus(N,A,b1,b2){const t0=Date.now();const sieve=new Uint8Array(Math.ceil((b2+1)/2));for(let p=3;p*p<=b2;p+=2)if(!sieve[p>>1])for(let i=p*p;i<=b2;i+=2*p)sieve[i>>1]=1;
const gcd=(a,b)=>{while(b){let s=a%b;a=b;b=s}return a<0n?-a:a},mod=(x)=>(x%N+N)%N;
function V(a,e){let x=2n,y=a;for(let b of e.toString(2)){let z=mod(x*y-a);if(b==='0'){y=z;x=mod(x*x-2n)}else{x=z;y=mod(y*y-2n)}}return x}
let x=A,stage=1,factors=[],n1=0,n2=0,nPairs=0;function test(v){let g=gcd(v,N);if(g>1n){factors.push(g===N?'whole-modulus':g.toString());return true}return false}
for(let p=2;p<=b1;p+=(p===2?1:2)){if(p>2&&sieve[p>>1])continue;let e=p;while(e*p<=b1)e*=p;x=V(x,e);n1++;if(n1%300===0&&test(x-2n))break}if(!factors.length)test(x-2n);const t1=Date.now();if(!factors.length){stage=2;const w=210,step=V(x,w),babies=Array.from({length:w/2+1},(_,j)=>V(x,j));let lastQ=-1,giant=0n,before=0n,mask=new Uint8Array(w/2+1),acc=1n;
for(let p=b1+1+(b1%2);p<=b2;p+=2){if(sieve[p>>1])continue;n2++;let q=Math.round(p/w),j=Math.abs(p-q*w);if(q!==lastQ){if(lastQ>=0&&q===lastQ+1){let nx=mod(giant*step-before);before=giant;giant=nx}else{giant=V(step,q);before=q===0?step:V(step,q-1)}mask.fill(0);lastQ=q}if(mask[j])continue;mask[j]=1;nPairs++;acc=acc*(giant-babies[j])%N;if(nPairs%1024===0){if(test(acc))break;acc=1n}}if(!factors.length)test(acc)}return{base:A.toString(),b1,b2,n1,n2,nPairs,stage,factors,stage1ms:t1-t0,millis:Date.now()-t0}}

const choice=process.argv[2],b=Number(process.argv[3]),base=BigInt(process.argv[4]),b1=Number(process.argv[5]),b2=Number(process.argv[6]);if(![13313,39937].includes(b)||!['minus','plus'].includes(choice)||!Number.isSafeInteger(b1)||!Number.isSafeInteger(b2)||b1<2||b2<b1||b2%2)throw Error('usage: node ab-pm.cjs minus|plus b base B1 even-B2');const N=(BigInt(b)**64n+1n)/2n;console.log(JSON.stringify((choice==='minus'?pminus:pplus)(N,base,b1,b2)));
