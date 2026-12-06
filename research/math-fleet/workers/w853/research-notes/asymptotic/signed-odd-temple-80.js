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

function bound(N,z,vmin,vmax,square,splus,sminus,fourierNorm,evenCap){
 const nInv=q(1,N),sd=sqrtup(mul(square,nInv)),uLo=q(178,1000),uHi=q(1783,10000),dev=q(82,1000),trialMax=q(517,1000),m=mul(q(2544,1000),vmax);
 const denLo=max(div(uLo,power(vmax,2)),sub(uLo,mul(2,add(mul(uHi,splus,z,nInv),mul(dev,sd)))));
 const denHi=min(div(uHi,power(vmin,2)),add(add(uHi,mul(2,add(mul(uHi,sminus,z,nInv),mul(dev,sd)))),div(mul(3,power(trialMax,2),square,nInv),power(vmin,4))));
 const lo=down(div(sub(q(88950,1000000),mul(q(255,100),z,nInv)),denHi)),
 hi=up(div(add(q(89170,1000000),mul(q(875,1000),z,nInv)),denLo));
 const rest0=sqrtup(sub(q(257,1000),power(div(q(88950,1000000),uHi),2)));
 const rest=add(mul(power(vmax,2),rest0),fourierNorm);
 const ec=mul(q(423,1000),sqrtup(mul(q(656,1000),z,nInv,power(cubeUpper(mul(z,nInv)),2))));
 const dr=add(mul(q(342,100),z,nInv),ec);
 const residual=up(add(add(mul(vmax,q(60,1000000)),mul(q(1,2),add(1,div(1,vmin)),trialMax,sd)),mul(m,dr)));
 if(!le(q(1,1000000),sub(lo,rest)))return {low:lo,high:null,rest,residual};
 const temple=up(add(hi,div(power(residual,2),mul(denLo,sub(lo,rest)))));
 return {low:lo,high:max(temple,evenCap,fourierNorm),rest,residual};
}
module.exports={bound};