"use strict";
const {refine}=require("./gram-even-resolvent");
const {continued}=require("./gram-continued-resolvent");
// Exact rational replay of the finite constants in cutoff-28000000.md.
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function q(x,den=1n){if(Array.isArray(x))return x;let s=String(x),[a,b=""]=s.split(".");let n=BigInt(a+b),d=10n**BigInt(b.length)*BigInt(den),g=gcd(n,d);return[n/g,d/g];}
function add(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*d+b*c,b*d),[0n,1n]);}
function mul(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*c,b*d),[1n,1n]);}
function inv(x){const[a,b]=q(x);return q(b,a);}
function sub(a,b){return add(a,mul(-1,b));}
function div(a,b){return mul(a,inv(b));}
function pow(a,k){const[b,c]=q(a);return q(b**BigInt(k),c**BigInt(k));}
const checks=[];function less(name,u,v){const[x,y]=sub(v,u);if(x<=0n||y<=0n)throw Error(name);checks.push(name);}

function upperRoot(x,k){const [a,b]=q(x),d=10000000000n,k0=BigInt(k);let hi=d,lo=0n;while(hi**k0*b<a*d**k0)hi*=2n;while(hi-lo>1n){const mid=(hi+lo)/2n;if(mid**k0*b>=a*d**k0)hi=mid;else lo=mid;}return q(hi,d);}
function greater(a,b){return sub(a,b)[0]>0n?a:b;}
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}

function verify(first,last,z){
 const out=[],U=1000000000n,LAMBDA=1000n,E=1000001n,F=1000000n,Z=1000000n;
 for(let n=first;n<=last;n++){const N=BigInt(n),a=approximate(n);let upper=1000000n,lower=1000000n;for(let i=0;2*i<n;i++){
  const c=Array(n).fill(0n);for(let j=0;j<n;j++)if(i!==j)c[Math.abs(i-j)]+=a[j];const mid=a[i];
  function side(sign){
   function price(k){const rank=[];for(let d=1;d<n;d++)rank.push([sign*c[d]+BigInt(k*d)*LAMBDA,d]);rank.sort((u,v)=>u[0]<v[0]?-1:u[0]>v[0]?1:u[1]-v[1]);let val=0n,en=0n;for(let h=0;h<n-1;h++){let dx=BigInt(h+1-rank[h][1]);val+=dx*rank[h][0];en+=dx*dx;}
    return {v:2000n*val+BigInt(k*z)*LAMBDA*N*N,e:en};}
   let lo=0,hi=10000000,best=price(0).v;while(hi-lo>1){let m=Math.floor((hi+lo)/2),b=price(m);if(b.v<best)best=b.v;if(1000n*b.e>N*N*BigInt(z))lo=m;else hi=m;}
   for(const k of [lo,hi]){const v=price(k).v;if(v<best)best=v;}
   const raw=mul(q(mid,U),q(best,2000n*U*N*N),q(E,F));
   const error=mul(q(mid,U),q(E,F),2,q(2544,1000),q(1,1000000),upperRoot(q(z,1000n*N),2));
   const a0=add(raw,error);return (a0[0]*Z+a0[1]-1n)/a0[1];
  }
  const h=1000000n+side(1n),l=1000000n-side(-1n);if(h>upper)upper=h;if(l<lower)lower=l;
 }
 out.push({order:n,lo:Number(lower),hi:Number(upper)});}
 return {orders:[first,last],cap:z,lo:Math.min(...out.map(v=>v.lo)),hi:Math.max(...out.map(v=>v.hi)),unit:1000000,rows:out};}
module.exports={verify};
