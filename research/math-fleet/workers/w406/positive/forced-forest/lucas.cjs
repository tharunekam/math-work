"use strict";

// Trial division and Lucas certificates give positive primality decisions.
// Miller-Rabin and Pollard rho only propose rejections or factors.
function certifiedPrimes(trialCeiling=4398046511103n) {
 const lim=Math.floor(Math.sqrt(Number(trialCeiling))), sieve=new Uint8Array(lim+1), small=[];
 for(let i=2;i<=lim;i++)if(!sieve[i]){small.push(i);for(let j=i*i;j<=lim;j+=i)sieve[j]=1}
 const known=new Map(), certs=new Map(), factored=new Map();
 const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r}return a};
 function pow(a,k,n){let r=1n;for(a%=n;k;k>>=1n,a=a*a%n)if(k&1n)r=r*a%n;return r}
 function probable(n){
   if(n<2n)return false;
   for(const p of [2n,3n,5n,7n,11n,13n,17n,19n])if(n%p===0n)return n===p;
   let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++}
   return [2n,3n,5n,7n,11n,13n,17n].every(a=>{let t=pow(a,d,n);
     if(t===1n||t===n-1n)return true;for(let k=1;k<s;k++){t=t*t%n;if(t===n-1n)return true}return false});
 }
 function split(n){
   for(let i=0;i<256&&i<small.length;i++){const p=BigInt(small[i]);if(n%p===0n)return p}
   for(let j=1n;j<=16n;j++){
     let x=2n,y=2n,acc=1n;
     const advance=w=>(w*w+j)%n;
     for(let i=0;i<262144;i++){x=advance(x);y=advance(advance(y));const d=x>y?x-y:y-x;acc=acc*d%n;
       if((i&63)===63){const g=gcd(acc,n);if(1n<g&&g<n)return g;if(g===n)break;acc=1n}}
   }
   return 0n;
 }
 function factor(n){
   if(n===1n)return [];
   if(factored.has(n))return factored.get(n);
   if(prime(n))return [n];
   const f=split(n);
   if(f<=1n||f>=n||n%f!==0n)return null;
   const l=factor(f),r=factor(n/f);if(!l||!r)return null;
   const v=l.concat(r);factored.set(n,v);return v;
 }
 function prime(n){
   if(known.has(n))return known.get(n);
   if(n<2n)return false;
   if(n<=trialCeiling){const a=Number(n);let good=true;
     for(const p of small){if(p*p>a)break;if(a%p===0){good=false;break}}
     known.set(n,good);return good;
   }
   if(!probable(n)){known.set(n,false);return false}
   const factors=factor(n-1n);if(!factors)return false;
   if(factors.reduce((a,k)=>a*k,1n)!==n-1n)throw Error("Product mismatch");
   const distinct=[...new Set(factors)];let witness=null;
   for(let a=2n;a<=1024n;a++)if(pow(a,n-1n,n)===1n&&distinct.every(q=>pow(a,(n-1n)/q,n)!==1n)){witness=a;break}
   if(witness===null)return false;
   certs.set(n,{n:String(n),witness:String(witness),factors:factors.map(String)});
   known.set(n,true);return true;
 }
 return {prime,certs,known};
}
module.exports={certifiedPrimes};