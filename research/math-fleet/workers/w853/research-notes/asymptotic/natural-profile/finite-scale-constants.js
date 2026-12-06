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

function verify(){
 const factor=q(1000001,1000000),tol=q(1,100000000),overlap=q(12,100);
 const ratio=div(add(1,tol),sub(1,tol)),X=div(mul(ratio,overlap),sub(1,mul(ratio,sub(1,overlap))));
 check(le(div(X,sub(1,tol)),power(factor,2)),"upper natural scale enclosure");
 check(le(mul(add(1,tol),X),power(factor,2)),"lower natural scale enclosure");
 const maxima={};function track(name,frac,order){if(!maxima[name]||!le(frac,maxima[name].value))maxima[name]={value:frac,order};}
 for(let n=500;n<=699;n++){
  const N=BigInt(n),a=approximate(n),den=N*N*SCALE*SCALE;let sum=0n,weighted=0n,s2=0n,z2=0n;
  let minA=a[0],maxA=0n,grad=0n;
  for(let i=0;i<n;i++){
   const w=a[i],j=BigInt(i),d=2n*j+1n-N;check(w>=SCALE&&w===a[n-1-i],"finite integer scale inputs");
   sum+=w;weighted+=j*w;s2+=w*w;z2+=w*w*d*d;
   if(w<minA)minA=w;if(w>maxA)maxA=w;
   if(i){let diff=w-a[i-1];if(diff<0n)diff=-diff;if(diff>grad)grad=diff;}
  }
  let left=0n;for(let i=0;i<n;i++){
   let err=a[i]*weighted-den;if(err<0n)err=-err;check(err*100000000n<=den,"exact row sums at "+n);
   left+=a[i];weighted+=2n*left-sum;
  }
  check(le(overlap,div(q(N*N-4n,8n*N*N),add(1,tol))),"finite interval overlap for scale comparison");
  const mx=mul(factor,q(maxA,SCALE)),mn=div(q(minA,SCALE),factor);
  const meanSquare=mul(power(factor,2),q(s2,N*SCALE**2n));
  const endpoints=mul(factor,q(a[0],SCALE));
  const increment=mul(N,add(q(grad,SCALE),mul(2,q(maxA,SCALE),sub(factor,1))));
  const variation=mul(2,sub(mx,mn));
  let rawRowSquare=0n;
  for(let i=0;i<n;i++){let z=BigInt(2*i+1-n),w=a[i]**2n*(s2*z*z+z2);if(w>rawRowSquare)rawRowSquare=w;}
  const norm2=mul(power(factor,4),q(rawRowSquare,4n*N**3n*SCALE**4n));
  check(le(q(1075,1000),mn)&&le(mx,q(256,100))&&le(increment,q(414,100))&&le(variation,q(297,100)),"range, increment and variation");
  check(le(norm2,q(140,100))&&le(endpoints,q(114,100))&&le(meanSquare,q(366,100)),"squared norm and scales");
  if(n>=100){check(le(endpoints,q(11,10))&&le(meanSquare,q(365,100)),"n>=100 normalization");}
  for(const [key,val] of Object.entries({inverseMinimum:div(1,mn),maximumScale:mx,largestIncrement:increment,totalVariation:variation,rowSquaredNorm:norm2,meanSquare,endpoint:endpoints}))track(key,val,n);
 }
 return {orders:[500,699],count:200,reportedUpperBounds:Object.fromEntries(Object.entries(maxima).map(([k,o])=>[k,{upperRoundedToNineDecimals:decimal(o.value),order:o.order}]))};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
