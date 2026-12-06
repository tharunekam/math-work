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

const unit=10n**35n;
function ceilDiv(x,y){return (x+y-1n)/y;}
function convert(x){return ceilDiv(x[0]*unit,x[1]);}
function binom(n,k){let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n-k+j)/BigInt(j);return x;}
// Output[k] bounds the absolute total of Taylor orders >=2 in nonpaired degree k.
function bounds(n,kmax,F,diagonal,sigma,quadraticMixed,minColor=2){
 const root=sqrtup(sigma),inv=sqrtup(q(1,n)),weights=[[],[]],P=[[unit]],D=[[0n]],out=[q(0)],fact=[1n],fall=[q(1)];
 for(let k=1;k<=kmax;k++){fact[k]=BigInt(k)*fact[k-1];fall[k]=mul(fall[k-1],q(n,n-k+1));}
 for(let l=2;l<=kmax;l++){
  weights[l]=[];for(let j=0;j<=l;j++){
   let cap;
   if(j===0){cap=l===2?sigma:l===3?q(66,1000):l===4?q(160,1000):l===5?q(74,1000):q(104,1000);}
   else if(j===1){cap=mul(l===2?root:l===3?sqrtup(q(160,1000)):sqrtup(q(104,1000)),F);if(l===2&&quadraticMixed&&le(quadraticMixed,cap))cap=quadraticMixed;}
   else{cap=mul(power(F,2),power(diagonal,j-2));}
   weights[l][j]=convert(mul(binom(l,j),sqrtup(cap),power(inv,l-2)));
  }
 }
 for(let k=1;k<=kmax;k++){
  P[k]=[];D[k]=[];let total=0n;
  for(let j=0;j<=k;j++){
   let pure=0n,other=0n;
   for(let l=2;l<=k;l++)for(let s=Math.max(0,j-k+l);s<=Math.min(j,l);s++){
    const z=weights[l][s],a=P[k-l][j-s],b=D[k-l][j-s];
    if(l===2){pure+=z*a;other+=z*b;}else{other+=z*(a+b);}
   }
   P[k][j]=ceilDiv(pure,BigInt(k)*unit);D[k][j]=ceilDiv(other,BigInt(k)*unit);
   if(j>=minColor){const p=P[k][j],d=D[k][j];total+=fact[k-j]*fact[j]*(2n*p*d+d*d);}
  }
  out[k]=mul(fall[k],q(total,unit*unit));
 }
 return out;
}
module.exports={bounds};