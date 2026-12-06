"use strict";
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

const unit=10000000n;
function up(x){x=q(x);return q((x[0]*unit+x[1]-1n)/x[1],unit);}
function down(x){x=q(x);return q(x[0]*unit/x[1],unit);}
function max(...xs){return xs.map(x=>q(x)).reduce((a,b)=>le(a,b)?b:a);}

function min(a,b){return le(a,b)?a:b;}
function cubeUpper(x){const k=1000000000n;let lo=0n,hi=k;while(hi**3n*x[1]<x[0]*k**3n)hi*=2n;
 while(hi-lo>1n){const m=(lo+hi)/2n;if(m**3n*x[1]<x[0]*k**3n)lo=m;else hi=m;}return q(hi,k);}
function smooth(N,z,m,e){const separate=up(add(mul(q(535,100),z,sqrtup(q(1,N))),mul(2,m,e,sqrtup(add(mul(q(221,1000),z,power(cubeUpper(div(z,N)),2)),div(z,mul(6,N,N)))))));
 const prefix=add(mul(q(221,1000),z,power(cubeUpper(div(z,N)),2)),div(z,mul(6,N,N)));
 const gram=sqrtup(add(mul(34,prefix),div(mul(50,power(z,2)),N)));return min(separate,gram);}
function refine(N,z,lo,hi,vmin,vmax,m,e,variation,gradient,fourth,rowSquare,entry,evenOp){
 const qPerSite=div(z,N), C=mul(m,add(variation,e)),neg=sub(1,lo),pos=sub(hi,1);
 if(!le(neg,pos)||!le(0,neg)||!le(0,sub(1,vmin))||!le(0,sub(vmax,1)))throw Error("raw enclosure");
 const B2=min(power(smooth(N,z,m,e),2),mul(div(z,2),add(mul(C,add(pos,neg)),mul(power(m,2),sub(pos,neg)))));
 const rawRow=up(add(add(rowSquare,div(mul(2,m,gradient,max(1,sub(mul(2,entry),1)),z),N)),
  add(mul(4,m,e,max(0,sub(entry,1)),q(656,1000),power(cubeUpper(qPerSite),2)),div(mul(2,power(m,4),z),N))));
 let square=null;
 for(let it=0;it<4;it++){
  const kappa=mul(div(power(vmax,2),lo),add(evenOp,sqrtup(div(mul(2,fourth,z),N))));
  if(!le(kappa,q(99,100)))break;
  square=up(mul(B2,power(div(vmax,mul(lo,sub(1,kappa))),2)));
  const t=max(sub(1,vmin),sub(vmax,1)),plus=add(mul(t,C,z),div(mul(hi,square),2)),minus=add(plus,div(mul(power(m,2),z),2));
  const err=div(sqrtup(div(mul(rawRow,square),N)),lo);
  const lowDen=sub(sub(1,div(minus,N)),err);
  if(!le(q(1,100),lowDen))break;
  const newLow=down(div(1,mul(hi,add(add(1,div(plus,N)),err))));
  const newHigh=up(div(1,mul(lo,lowDen)));
  vmin=max(vmin,newLow);vmax=min(vmax,newHigh);
 }
 return {vmin,vmax,square,rawRow};
}
module.exports={refine};