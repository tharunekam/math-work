"use strict";
const fs = require("fs");
function check(b,msg){ if(!b)throw new Error(msg); }
function gcd(x,y){ x=x<0n?-x:x; while(y){const r=x%y;x=y;y=r;} return x; }
function q(x,y=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);if(y<0n){x=-x;y=-y;} const g=gcd(x,y);return [x/g,y/g];}
function add(a,b){a=q(a);b=q(b);return q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function mul(...xs){return xs.map(x=>q(x)).reduce((a,b)=>q(a[0]*b[0],a[1]*b[1]),q(1));}
function div(a,b){b=q(b);return mul(a,q(b[1],b[0]));}
function sub(a,b){return add(a,mul(-1,b));}
function le(a,b){return sub(a,b)[0]<=0n;}
function power(a,k){a=q(a);return q(a[0]**BigInt(k),a[1]**BigInt(k));}
function sqrtup(a){a=q(a);const base=1000000000n;let l=0n,h=base;
 while(h*h*a[1]<a[0]*base*base)h*=2n;
 while(h-l>1n){const y=(l+h)/2n;if(y*y*a[1]<a[0]*base*base)l=y;else h=y;}return q(h,base);}
function decimal(a){a=q(a);return Number((a[0]*1000000000n+a[1]-1n)/a[1])/1e9;}
const SCALE=1000000000n;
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

function verify(profile){
 const M=BigInt(profile.cells),G=BigInt(profile.units),s=profile.values.map(BigInt);
 const F=1000001n,D=1000000n;
 const levels=[21,30,50,70,100,150,200,300,400,500,600,700,800,900];
 const worst=new Map(levels.map(n=>[n,{ratio:q(1),order:n,site:0}]));
 for(let n=21;n<1000;n++){
  const a=approximate(n),N=BigInt(n);
  // Independent finite-scale verification is in natural-finite-scales.js for these exact approximants.
  for(let i=0;i<n;i++){
   const pos=BigInt(2*i+1)*M-N;
   let j=pos/(2n*N);if(j<0n)j=0n;if(j>=M-1n)j=M-2n;
   const off=pos-2n*N*j,k=Number(j);
   const numerator=s[k]*2n*N+off*(s[k+1]-s[k]);
   const h=2n*N*G*a[i],raw=numerator*SCALE;
   const num=(h>raw?h:raw)*F,den=(h>raw?raw:h)*D;
   for(const cutoff of levels){if(cutoff>n)break;let item=worst.get(cutoff);
    if(item.ratio[0]*den<num*item.ratio[1])worst.set(cutoff,{ratio:q(num,den),order:n,site:i});
   }
  }
 }
 return levels.map(n=>{const x=worst.get(n);return{minimum:n,maximum:999,multiplicativeUpper:decimal(x.ratio),worstOrder:x.order,worstSite:x.site};});
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
