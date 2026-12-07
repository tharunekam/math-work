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

function verifyNaturalProfile(profile){
 const n=1000n,G=BigInt(profile.units),K=BigInt(profile.cells);
 check(K===4096n&&G===1000000n,"existing W853 natural profile");
 const a=profile.values.map(BigInt),coords=a.map((_,i)=>BigInt(2*i+1));
 const d=2n*K*G*G;let max=0n,ww=0n,zz=0n,fourth=0n;
 for(let i=0;i<a.length;i++){
   const b=BigInt(2*i+1-4096);ww+=a[i]*a[i];zz+=a[i]*a[i]*b*b;fourth+=a[i]**4n;
 }
 for(let i=1;i<4096;i+=4){
  let t=0n;for(let j=1;j<4096;j+=4){
   const dist=coords[i]>coords[j]?coords[i]-coords[j]:coords[j]-coords[i];
   const v=d-a[i]*a[j]*dist;t+=v<0n?-v:v;
  }if(t>max)max=t;
 }
 const gram=q(ww,K*G**2n),moment=q(zz,4n*K**3n*G**2n),step=mul(2,q(255,100),q(48,100000));
 const errA=add(step,q(116,8n*n*n)),errB=add(div(step,12),q(65,8n*n*n));
 const upper=div(add(gram,errA),sub(1,q(26,100000)));
 const lower=sub(mul(2,sub(gram,errA),sub(moment,errB),sub(1,q(52,100000))),1);
 check(le(upper,q(365,100))&&le(q(307,1000),lower),"natural second moments");
 const fourthError=add(mul(4,power(q(255,100),3),q(48,100000)),div(mul(4,power(q(255,100),3),4),4n*n));
 const fourthBound=div(add(q(fourth,K*G**4n),fourthError),sub(1,q(52,100000)));
 check(le(fourthBound,q(175,10)),"natural fourth moment");
 const L=q(1671,100);
 const limit=add(q(max,1024n*d),add(mul(L,add(q(57,64*1024),q(1,4n*n))),q(262,1000000)));
 check(le(limit,q(605,1000)),"natural row one-norm");
 return {naturalRowL1Upper:decimal(limit),naturalMeanScaleSquaredUpper:decimal(upper),
   naturalFrobeniusSquaredLowerUsed:".307"};
}

const unit=10000000n;
function up(x){x=q(x);return q((x[0]*unit+x[1]-1n)/x[1],unit);}
function down(x){x=q(x);return q(x[0]*unit/x[1],unit);}
function cubert(x){x=q(x);let a=0n,b=unit;while(b**3n*x[1]<x[0]*unit**3n)b*=2n;
 while(b-a>1n){const v=(a+b)/2n;if(v**3n*x[1]<x[0]*unit**3n)a=v;else b=v;}return q(b,unit);}
function max(...xs){return xs.map(x=>q(x)).reduce((a,b)=>le(a,b)?b:a);}
function explow(x,k){let a=q(1),b=a;for(let i=1;i<=k;i++){a=div(mul(a,x),i);b=add(b,a);}return b;}
function expup(x,k){const a=div(mul(power(x,k+1)),Array.from({length:k+1},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n));return up(add(explow(x,k),div(a,sub(1,div(x,k+2)))));}
const N=1000,r=34,m=q(256,100),l=q(1075,1000),e=q(11,10),V0=q(365,100),lambda0=q(562,1000);
function cell(low,high){
 const rho=up(sqrtup(div(high,N))),dr=up(sqrtup(high)),ratio=up(cubert(div(high,N)));
 const minRow=down(sub(1,div(mul(m,q(414,100),high),N)));
 const maxRow=up(add(sub(2,minRow),mul(2,m,e,q(656,1000),power(ratio,2))));
 const raw=down(sub(sub(q(38,100),mul(m,sqrtup(mul(2,V0)),rho)),sub(1,minRow)));
 const B=down(div(raw,maxRow)),R=up(div(maxRow,minRow)),den=sub(1,mul(R,sub(1,B)));
 check(le(q(1,100),den),"positive scale enclosure");
 const X=up(div(mul(R,B),den)),vmin=down(div(1,sqrtup(mul(maxRow,X)))),vmax=up(sqrtup(div(X,minRow)));
 const M=mul(m,vmax),edge=mul(e,vmax),V=mul(V0,power(vmax,2)),width=sub(vmax,vmin);
 const varV=div(power(width,2),4),scaleLow=mul(l,vmin);
 const tv=up(div(add(mul(power(vmax,3),q(297,100)),mul(2,power(M,2),edge,rho)),sub(1,mul(2,power(M,2),rho))));
 const grad=up(div(add(mul(power(vmax,3),q(414,100)),mul(2,power(M,2),edge,dr)),sub(1,mul(q(141422,100000),power(M,2),rho))));
 const four=up(mul(q(175,10),power(vmax,4))),wm=mul(M,vmax),we=mul(edge,vmax),
  wtv=up(add(mul(2,vmax,tv),mul(power(vmax,2),q(297,100)))),
  wg=up(add(mul(2,vmax,grad),mul(power(vmax,2),q(414,100)))),w2=up(mul(V,power(vmax,2)));
 function min(a,b){return le(a,b)?a:b;}
 function upFine(a){const k=1000000000000n;return q((a[0]*k+a[1]-1n)/a[1],k);}
 let sumsW=q(0),sumsA=q(0); // 1/pi < 8/25.
 for(let j=1;j<=N;j++){const z=q(j,N),wEdge=min(wm,add(we,mul(z,wg))),bEdge=min(M,add(edge,mul(z,grad)));
   const a=min(mul(4,w2),mul(z,add(add(mul(2,power(wEdge,2)),mul(min(wm,mul(wg,z)),wtv)),mul(2,four))));
   const b=min(mul(4,V),mul(z,add(mul(2,power(bEdge,2)),mul(min(M,mul(grad,z)),tv))));
   const weight=q(32,25*(4*j*j-1));sumsW=add(sumsW,upFine(mul(weight,a)));sumsA=add(sumsA,upFine(mul(weight,b)));
 }
 const tailWeight=q(16,25*(2*N+1));sumsW=add(sumsW,mul(tailWeight,4,w2));sumsA=add(sumsA,mul(tailWeight,4,V));
 const mixed=up(mul(high,power(add(sqrtup(sumsW),sqrtup(mul(lambda0,varV,sumsA))),2)));
 const change=up(mul(2,power(M,2),rho)),lam=up(add(sqrtup(add(add(power(mul(lambda0,power(vmax,2)),2),power(change,2)),mul(2,mixed))),varV));
 const traceC=up(add(add(power(vmax,2),varV),mul(V,sqrtup(mul(2,high)))));
 const D=up(max(1,sub(add(mul(q(178,100),power(vmax,2)),mul(power(M,2),dr)),1)));
 const row=up(add(add(q(605,1000),max(sub(1,power(vmin,2)),sub(power(vmax,2),1))),mul(M,sqrtup(mul(2,V)),rho)));
 const naturalDiff=max(sub(1,power(vmin,2)),sub(power(vmax,2),1));
 const rowSquare=up(power(add(add(sqrtup(q(78,100)),mul(naturalDiff,sqrtup(q(178,100)))),mul(power(M,2),sqrtup(mul(2,high)),sqrtup(q(1,N)))),2));
 const h=lam;check(le(rowSquare,mul(D,h)),"suppressed-path diagonal bound");
 const cross=up(add(add(mul(V,power(M,2)),mul(2,power(M,3),tv)),add(mul(power(M,2),power(edge,2)),mul(M,add(tv,edge)))));
 const crossLow=down(sub(sub(mul(q(307,1000),power(vmin,4)),mul(2,power(vmax,2),lambda0,varV)),div(mul(2,cross,high),N)));
 check(le(0,crossLow),"positive lower Frobenius bound");
 const v=up(sqrtup(div(D,N))),c=[q(1)],p=[q(1)];let adverse=q(0),factor=q(1);
 for(let k=1;k<=r;k++){
   let a=q(0),b=q(1);for(let j=2;j<=k;j++){a=add(a,mul(h,b,c[k-j]));b=mul(b,v);}
   c[k]=div(a,k);p[k]=k%2?q(0):div(mul(h,p[k-2]),k);
   factor=mul(factor,k,q(N,N-k+1));adverse=add(adverse,mul(factor,sub(power(c[k],2),power(p[k],2))));
 }
 const k=r+1,geometric=mul(lam,sqrtup(q(k+1,k)));
 check(le(geometric,q(99,100)),"geometric Wick tail");
 const tail=up(div(mul(q(272,100),sqrtup(k),power(lam,k),expup(sub(div(traceC,lam),1),24)),sub(1,geometric)));
 const normalized=down(sub(sub(add(add(1,div(crossLow,2)),div(power(crossLow,2),8)),adverse),tail));
 check(le(0,normalized),"positive stochastic permanent");
 const endpoint=down(mul(normalized,explow(mul(low,sub(power(scaleLow,2),q(1,256))),5)));
 return {endpoint,normalized,adverse:up(adverse),tail,scaleLow,lam,traceC};
}
function verify(profile){
 const natural=verifyNaturalProfile(profile);let worst=10,worstAt=0,smallestStoch=10;
 for(let i=65;i<200;i++){const x=cell(q(i,1000),q(i+1,1000));
  check(le(q(1210013,1000000),x.endpoint),"capacity + perturbed Wick bound at "+i);
  const y=decimal(x.endpoint);if(y<worst){worst=y;worstAt=i;}
  smallestStoch=Math.min(smallestStoch,decimal(x.normalized));
 }
 return {minimumOrder:N,displacementInterval:["65/1000","200/1000"],qCells:135,lowDegreeCut:r,
  naturalProfile:natural,worstLeftEndpoint:worstAt+"/1000",worstLowerRoundedToSevenDecimals:worst,
  smallestStochasticFactorLower:smallestStoch,requiredUpper:"1.210013",
  result:"per(A)/per(D) >= exp(L/(256 n^2)) in the indicated interval"};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
