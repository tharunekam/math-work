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
function finite(receipt){
 const record=new Map(receipt.rows.map(r=>[r.n,BigInt(r.natural)]));
 const factor=q(1000001,1000000),rawErr=q(1,100000000),om=q(12,100);
 const R=div(add(1,rawErr),sub(1,rawErr)),X=div(mul(R,om),sub(1,mul(R,sub(1,om))));
 check(le(div(X,sub(1,rawErr)),power(factor,2)),"endpoint scale stability");
 let maxTrace=q(0),maxRatio=q(0),worstTrace=0,worstRatio=0;
 for(let n=21;n<700;n++){
  const a=approximate(n),N=BigInt(n),den=N*N*SCALE*SCALE;
  let sum=0n,w=0n,s2=0n,z2=0n,prod=1n,fac=1n;
  for(let i=0;i<n;i++){
   const y=a[i],c=BigInt(2*i+1-n);
   check(y>=SCALE&&y===a[n-1-i],"symmetric test vector");
   sum+=y;w+=BigInt(i)*y;s2+=y*y;z2+=y*y*c*c;
   if(n<=109){prod*=y;fac*=BigInt(i+1);}
  }
  let left=0n;
  for(let i=0;i<n;i++){
    const e=a[i]*w-den;
    check((e<0n?-e:e)*100000000n<=den,"raw target at "+n);
    left+=a[i];w+=2n*left-sum;
  }
  check(le(om,div(q(N*N-4n,8n*N*N),add(1,rawErr))),"enclosure overlap");
  const tr=sub(mul(power(factor,4),q(s2*z2,2n*N**4n*SCALE**4n)),1);
  check(le(tr,q(315,1000)),"finite Frobenius trace "+n);
  if(!le(tr,maxTrace)){maxTrace=tr;worstTrace=n;}
  if(n<=109){
    const ratio=mul(q(record.get(n)*prod*prod,N**N*fac*SCALE**(2n*N)),power(factor,2*n));
    check(le(ratio,q(1198,1000)),"archived exact permanent at "+n);
    if(!le(ratio,maxRatio)){maxRatio=ratio;worstRatio=n;}
  }
 }
 return {ordersChecked:[21,699],traceSquareUpper:decimal(maxTrace),traceWorstOrder:worstTrace,
 naturalPermanentOrderRange:[21,109],directRatioUpper:decimal(maxRatio),directWorstOrder:worstRatio};
}
function cutoff(n,r,goal){
 const L=q(562,1000),sigma=q(315,1000),root=sqrtup(sigma),small=sqrtup(q(1,n)),c=[q(1)];
 let factor=q(1),sum=q(1);
 for(let k=1;k<=r;k++){
  let u=q(0),p=q(1);for(let j=2;j<=k;j++){u=add(u,mul(root,p,c[k-j]));p=mul(p,small);}
  c[k]=div(u,k);factor=mul(factor,k,q(n,n-k+1));
  if(k%2===0)sum=add(sum,mul(factor,power(c[k],2)));
 }
 const d=r+2,ratio=mul(power(L,2),sqrtup(q(d+2,d)));
 const tail=div(mul(q(272,100),q(219,100),sqrtup(d),power(L,d)),sub(1,ratio));
 const total=add(sum,tail);check(le(total,q(goal,1000)),"Newton threshold "+n);
 return {orderAtLeast:n,highestEvenDegree:r,lowDegreeUpper:decimal(sum),tailUpper:decimal(tail),
  totalUpper:decimal(total),target:goal/1000};
}
function expUpper(x,k=15){let a=q(1),b=q(1);for(let i=1;i<=k;i++){a=div(mul(a,x),i);b=add(b,a);}
 return add(b,div(div(mul(a,x),k+1),sub(1,div(x,k+2))));}
function verify(receipt){
 check(le(expUpper(1),q(272,100)),"exp(1)");check(le(expUpper(sub(q(1000,562),1)),q(219,100)),"tail exponential");
 const finiteProfile=finite(receipt);
 return {finiteProfile,largeOrderTrace:"For n>=700 use natural-radial-strata.md, trace(B^2)<.315.",
 NewtonBounds:[[110,14,1236],[150,16,1226],[200,20,1220],[300,22,1215],[500,28,1212],[700,32,1211],[1000,36,1211]].map(x=>cutoff(...x))};
}
module.exports={verify};
if(require.main===module){console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));}
