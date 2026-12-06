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
function computeTail(N,r,eta,xi,F2,leading,firstTrace){
 const sigma=min(eta,xi),rest=max(0,sub(F2,power(leading,2))),upU=1000000000000000000000000000000n;
 function fine(y){y=q(y);return q((y[0]*upU+y[1]-1n)/y[1],upU);}
 const K=58,b=[q(1)],mom=[q(0),firstTrace];let a=eta,t=q(1),sum=q(0);
 for(let j=2;j<K;j++){a=fine(mul(a,eta));mom[j]=fine(add(a,mul(rest,t)));t=fine(mul(t,sigma));}
 for(let j=1;j<K;j++){let v=q(0);for(let l=1;l<=j;l++)v=add(v,mul(mom[l],b[j-l]));b[j]=fine(div(v,j));if(j>r)sum=add(sum,fine(mul(q(272,100),sqrtup(q(j)),b[j])));}
 // A coefficientwise one-radius bound handles every remaining k >= K.
 const beta=max(1,div(F2,power(eta,2)));let wb=q(1);for(let j=0;j<K;j++)wb=fine(mul(wb,div(add(beta,j),j+1)));
 const rho=mul(eta,div(add(K,beta),K+1),sqrtup(q(K+1,K)));
 if(!le(rho,q(99,100)))return null;
 const x=max(0,sub(div(firstTrace,eta),beta));let e=q(1),term=q(1);for(let j=1;j<=28;j++){term=fine(div(mul(term,x),j));e=add(e,term);}
 const ratio=div(x,30);if(!le(ratio,q(99,100)))return null;const expBound=add(e,div(mul(term,div(x,29)),sub(1,ratio)));
 return up(add(sum,div(mul(q(272,100),sqrtup(q(K)),wb,power(eta,K),expBound),sub(1,rho))));
}
module.exports={computeTail};