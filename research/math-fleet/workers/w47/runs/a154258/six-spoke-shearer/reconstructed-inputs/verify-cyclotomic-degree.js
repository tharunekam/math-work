"use strict";
function primeInt(n){if(!Number.isSafeInteger(n)||n<2)return false;for(let q=2;q*q<=n;q++)if(n%q===0)return false;return true;}
function gcdInt(a,b){while(b)[a,b]=[b,a%b];return a;}
function gaussianPolynomial(d,n) {
 for(let s=d+1;s<10000;s+=d){
  if(!primeInt(s))continue;
  const target=Number(n%BigInt(s));if(!target)continue;
  let root=2,logs,vals;
  for(;root<s;root++){logs=new Map();vals=[];let x=1;
   while(!logs.has(x)){logs.set(x,vals.length);vals.push(x);x=x*root%s;}
   if(vals.length===s-1)break;
  }
  if(gcdInt(logs.get(target),d)!==1)continue;
  const one=()=>Array(s).fill(0n);
  let cs=[one()];cs[0][0]=1n;
  for(let i=0;i<d;i++){
   const next=Array.from({length:cs.length+1},one);
   for(let t=0;t<cs.length;t++)for(let j=0;j<s;j++)if(cs[t][j]!==0n){
    next[t+1][j]+=cs[t][j];
    for(let k=i;k<s-1;k+=d)next[t][(j+vals[k])%s]-=cs[t][j];
   }
   cs=next;
  }
  const coeff=cs.map(v=>{if(v.slice(1).some(z=>z!==v[1]))throw Error("period invariance");return v[0]-v[1];});
  if(coeff.pop()!==1n)throw Error("nonmonic");
  return {s,root,polynomial:coeff.map(String)};
 }
 throw Error("no auxiliary period prime");
}
function algebra(n,h){
 const d=h.length,one=Array(d).fill(0n);one[0]=1n;
 const zero=Array(d).fill(0n),red=x=>{const r=x%n;return r<0n?r+n:r};
 function mul(a,b){
  const t=Array(2*d-1).fill(0n);
  if(a===b){for(let i=0;i<d;i++){t[2*i]+=a[i]*a[i];for(let j=0;j<i;j++)t[i+j]+=2n*a[i]*a[j];}}
  else for(let i=0;i<d;i++)for(let j=0;j<d;j++)t[i+j]+=a[i]*b[j];
  for(let k=2*d-2;k>=d;k--)if(t[k]!==0n)for(let i=0;i<d;i++)if(h[i])t[k-d+i]-=t[k]*h[i];
  return t.slice(0,d).map(red);
 }
 function pow(a,k){let u=one;while(k){if(k&1n)u=mul(u,a);k>>=1n;if(k)a=mul(a,a);}return u;}
 function geometric(a,k){let u=one,sum=zero;for(const bit of k.toString(2)){
   const t=mul(u,sum);sum=sum.map((v,i)=>red(v+t[i]));u=mul(u,u);
   if(bit==="1"){sum=sum.map((v,i)=>red(v+u[i]));u=mul(u,a);}
  }return sum;
 }
 return {one,zero,mul,pow,geometric};
}
function makeExtension(n,d,primes){
 const h=gaussianPolynomial(d,n),lib=algebra(n,h.polynomial.map(BigInt));
 const order=n**BigInt(d)-1n,R=primes.reduce((v,q)=>v*BigInt(q),1n);
 if(order%R)throw Error("unsuitable order factors");
 const pending=new Set(primes),elements=[];
 for(let seed=1;seed<=16&&pending.size;seed++){
  const a=Array(d).fill(0n);a[0]=BigInt(seed);a[1]=1n;
  const gamma=lib.pow(a,order/R);
  for(const q of pending){
   const beta=lib.pow(gamma,R/BigInt(q));
   if(lib.geometric(beta,BigInt(q)).some(x=>x!==0n))continue;
   elements.push({q,seed,element:beta.map(String)});pending.delete(q);
  }
 }
 if(pending.size)throw Error("could not obtain all cyclotomic divisibilities "+[...pending]);
 return {degree:d,...h,elements};
}
function auditExtension(n,row){
 const d=row.degree,H=row.polynomial.map(BigInt);
 if(d!==H.length||d<1)throw Error("degree");
 const mod=v=>{v%=n;return v<0n?v+n:v;};
 // Horner multiplication by a variable followed by monic reduction.
 function mul(a,b){
  const out=Array(d).fill(0n);
  for(let j=d-1;j>=0;j--){
   const old=out[d-1];
   for(let i=d-1;i>=0;i--)out[i]=mod((i?out[i-1]:0n)-old*H[i]+b[j]*a[i]);
  }
  return out;
 }
 const one=Array(d).fill(0n);one[0]=1n;
 for(const z of row.elements){if(!primeInt(z.q)||n%BigInt(z.q)===0n)throw Error("cyclotomic characteristic");
  const beta=z.element.map(BigInt);if(beta.length!==d)throw Error("dimension");
  let a=beta,b=one,pa=one,sb=Array(d).fill(0n),k=z.q;
  while(k){if(k%2){const extra=mul(pa,b);sb=sb.map((v,i)=>mod(v+extra[i]));pa=mul(pa,a);}
   const extra=mul(a,b);b=b.map((v,i)=>mod(v+extra[i]));a=mul(a,a);k=Math.floor(k/2);}
  if(sb.some(v=>v!==0n)||pa.some((v,i)=>v!==one[i]))throw Error("cyclotomic certificate "+z.q);
 }
 return true;
}
module.exports={primeInt,gaussianPolynomial,algebra,makeExtension,auditExtension};
