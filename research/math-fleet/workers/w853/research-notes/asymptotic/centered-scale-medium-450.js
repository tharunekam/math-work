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
 const n=400n,G=BigInt(profile.units),K=BigInt(profile.cells);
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
 const upperMoment=div(add(moment,errB),sub(1,q(26,100000)));let maxSquaredRow=q(0);
 for(let i=0;i<a.length;i++){
   const c=q(BigInt(Math.abs(2*i+1-4096)+1),2n*K);
   const ai2=div(power(add(q(a[i],G),q(48,100000)),2),sub(1,q(26,100000)));
   const row=sub(mul(ai2,add(upperMoment,mul(upper,power(c,2)))),1);
   if(!le(row,maxSquaredRow))maxSquaredRow=row;
 }
 check(le(maxSquaredRow,q(4,10)),"natural centered row square");
 check(le(upper,q(365,100))&&le(q(307,1000),lower),"natural second moments");
 const fourthError=add(mul(4,power(q(255,100),3),q(48,100000)),div(mul(4,power(q(255,100),3),4),4n*n));
 const fourthBound=div(add(q(fourth,K*G**4n),fourthError),sub(1,q(52,100000)));
 check(le(fourthBound,q(175,10)),"natural fourth moment");
 const L=q(1671,100);
 const limit=add(q(max,1024n*d),add(mul(L,add(q(57,64*1024),q(1,4n*n))),q(262,1000000)));
 check(le(limit,q(622,1000)),"natural row one-norm");
 return {naturalRowL1Upper:decimal(limit),naturalMeanScaleSquaredUpper:decimal(upper),
   naturalCenteredRowSquaredUpper:decimal(maxSquaredRow)};
}

const unit=10000000n;
function up(x){x=q(x);return q((x[0]*unit+x[1]-1n)/x[1],unit);}
function down(x){x=q(x);return q(x[0]*unit/x[1],unit);}
function cubert(x){x=q(x);let a=0n,b=unit;while(b**3n*x[1]<x[0]*unit**3n)b*=2n;
 while(b-a>1n){const v=(a+b)/2n;if(v**3n*x[1]<x[0]*unit**3n)a=v;else b=v;}return q(b,unit);}
function max(...xs){return xs.map(x=>q(x)).reduce((a,b)=>le(a,b)?b:a);}
function explow(x,k){let a=q(1),b=a;for(let i=1;i<=k;i++){a=div(mul(a,x),i);b=add(b,a);}return b;}
function expup(x,k){const a=div(mul(power(x,k+1)),Array.from({length:k+1},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n));return up(add(explow(x,k),div(a,sub(1,div(x,k+2)))));}
const m=q(2542,1000),l=q(1083,1000),e=q(1085,1000),V0=q(3644,1000),lambda0=q(506,1000);
function cell(N,r,rawFloor,low,high){
 const rho=up(sqrtup(div(high,N))),dr=up(sqrtup(high)),ratio=up(cubert(div(high,N)));
 const minRow=down(sub(1,div(mul(m,q(3923,1000),high),N)));
 const maxRow=up(add(sub(2,minRow),mul(2,m,e,q(656,1000),power(ratio,2))));
 const raw=down(sub(sub(q(38,100),mul(m,sqrtup(mul(2,V0)),rho)),sub(1,minRow)));
 const B=down(div(max(raw,rawFloor),maxRow)),R=up(div(maxRow,minRow)),den=sub(1,mul(R,sub(1,B)));
 check(le(q(1,100),den),"positive scale enclosure");
 const X=up(div(mul(R,B),den)),vmin=down(div(1,sqrtup(mul(maxRow,X)))),vmax=up(sqrtup(div(X,minRow)));
 const M=mul(m,vmax),edge=mul(e,vmax),V=mul(V0,power(vmax,2)),width=sub(vmax,vmin);
 const varV=div(power(width,2),4),scaleLow=mul(l,vmin);
 const tv=up(div(add(mul(power(vmax,3),q(2917,1000)),mul(2,power(M,2),edge,rho)),sub(1,mul(2,power(M,2),rho))));
 const grad=up(div(add(mul(power(vmax,3),q(3923,1000)),mul(2,power(M,2),edge,dr)),sub(1,mul(q(141422,100000),power(M,2),rho))));
 const t=max(sub(1,vmin),sub(vmax,1)),bs=down(mul(B,div(vmin,vmax))),v2=q(391,1000),av=up(mul(div(vmax,minRow),add(div(add(mul(m,add(q(2917,1000),e)),power(m,2)),bs),div(power(m,2),2))));
 const raw1=mul(m,add(q(2917,1000),e)),splus=add(mul(t,raw1),div(mul(maxRow,t,av),2)),sminus=add(splus,div(power(m,2),2));
 const upp=mul(div(high,N),add(mul(4,add(mul(q(276,1000),splus),mul(q(115,1000),av))),mul(6,v2,power(vmax,2),t,av)));
 const invFrobError=mul(div(high,N),add(mul(4,add(mul(q(276,1000),sminus),mul(q(115,1000),av))),div(mul(10,v2,t,av),power(vmin,6))));
 const Xfro2=le(add(q(31091,100000),upp),mul(q(31091,100000),power(vmax,4)))?add(q(31091,100000),upp):mul(q(31091,100000),power(vmax,4));
 const tf=le(add(q(31091,100000),invFrobError),div(q(31091,100000),power(vmin,4)))?add(q(31091,100000),invFrobError):div(q(31091,100000),power(vmin,4));
 const sw=add(mul(2,splus),mul(t,av)),spv=div(add(sw,mul(add(2,t),av)),2);
 const mass=min(power(vmax,2),add(1,div(mul(sw,high),N))),opx=min(mul(lambda0,power(vmax,2)),add(lambda0,div(mul(spv,high),N)));
 const dual=div(power(sub(q(31087,100000),div(mul(add(power(m,2),q(1642,100)),high),N)),2),tf);
 const four=up(mul(q(1642,100),power(vmax,4))),wm=mul(M,vmax),we=mul(edge,vmax),
  wtv=up(add(mul(2,vmax,tv),mul(power(vmax,2),q(2917,1000)))),
  wg=up(add(mul(2,vmax,grad),mul(power(vmax,2),q(3923,1000)))),w2=up(mul(V,power(vmax,2)));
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
 const change=up(mul(M,sqrtup(mul(2,V)),rho)),lam=up(add(sqrtup(add(add(Xfro2,power(change,2)),mul(2,mixed))),varV));
 const traceC=up(add(add(mass,varV),mul(V,sqrtup(mul(2,high)))));
 const D=up(max(1,sub(add(mul(q(1724,1000),power(vmax,2)),mul(power(M,2),dr)),1)));
 const row=up(add(add(q(605,1000),max(sub(1,power(vmin,2)),sub(power(vmax,2),1))),mul(M,sqrtup(mul(2,V)),rho)));
 const naturalDiff=max(sub(1,power(vmin,2)),sub(power(vmax,2),1));
 const rowSquare=up(power(add(add(sqrtup(q(391,1000)),mul(naturalDiff,sqrtup(q(1724,1000)))),mul(power(M,2),sqrtup(mul(2,high)),sqrtup(q(1,N)))),2));
 const h=max(lam,div(rowSquare,D));
 const cross=up(add(add(mul(V,power(M,2)),mul(2,power(M,3),tv)),add(mul(power(M,2),power(edge,2)),mul(M,add(tv,edge)))));
 const crossLow=down(sub(sub(mul(q(30985,100000),power(vmin,4)),mul(2,power(vmax,2),lambda0,varV)),div(mul(2,cross,high),N)));
 check(le(0,crossLow),"positive lower Frobenius bound");
 const x=opx,z=change;
 const eta=min(h,up(add(varV,div(add(add(x,z),sqrtup(add(power(sub(x,z),2),mul(4,mixed)))),2))));
 const dratio=div(power(h,2),power(eta,2)),R0=max(1,sub(mul(q(1724,1000),power(vmax,2)),1)),
   reg=up(add(sqrtup(q(391,1000)),mul(naturalDiff,sqrtup(q(1724,1000))))),
   n2=up(mul(power(M,2),sqrtup(div(mul(2,high),N)))), dE=up(mul(power(M,2),dr)), supLong=div(rowSquare,eta);
 const moments=[q(0),q(0),eta];
 function binom(k,j){let t=1n;for(let i=0;i<j;i++)t=t*BigInt(k-i)/BigInt(i+1);return t;}
 for(let j=3;j<=r;j++){
   let a=add(mul(power(reg,2),power(R0,j-2)),mul(j,reg,n2,power(R0,j-2)));
   for(let u=2;u<=j;u++)a=add(a,mul(binom(j,u),power(R0,j-u),power(n2,2),power(dE,u-2)));
   const long=mul(rowSquare,power(supLong,j-2)),loop=mul(power(div(power(h,2),eta),2),power(supLong,j-2));
   moments[j]=up(sqrtup(max(a,long,loop)));
 }
 const c=[q(1)],p=[q(1)],infl=[q(1)],blocks=[q(0)];let adverse=q(0),factor=q(1),nf=q(1);
 const inv=up(sqrtup(q(1,N)));
 for(let k=1;k<=r;k++){
   let a=q(0);for(let j=2;j<=k;j++)a=add(a,mul(moments[j],power(inv,j-2),c[k-j]));
   c[k]=div(a,k);p[k]=k%2?q(0):div(mul(eta,p[k-2]),k);
   factor=mul(factor,k);nf=mul(nf,q(N,N-k+1));blocks[k]=mul(factor,sub(power(c[k],2),power(p[k],2)));
   if(k%2===0){const j=k/2;infl[j]=div(mul(infl[j-1],power(eta,2),add(j-1,div(sub(dratio,1),2))),j);}
   let ec=q(0);for(let j=0;2*j<=k;j++)ec=add(ec,mul(infl[j],blocks[k-2*j]));
   adverse=add(adverse,mul(nf,ec));
 }
 const first=r+1,beta=max(1,div(power(lam,2),power(eta,2)));
 let wb=q(1);for(let j=0;j<first;j++)wb=mul(wb,div(add(beta,j),j+1));
 const geometric=mul(eta,div(add(first,beta),first+1),sqrtup(q(first+1,first)));
 check(le(geometric,q(99,100)),"geometric tail");
 const tail=up(div(mul(q(272,100),sqrtup(first),wb,power(eta,first),expup(max(0,sub(div(traceC,eta),beta)),24)),sub(1,geometric)));
 const sp=down(mul(power(vmin,2),div(sub(q(754,100000),div(mul(q(69,100),high),N)),q(1546,100000))));
 check(le(0,sp),"positive odd spectral witness");
 const dd=[q(1)];let lead=q(1);const maximumOrder=499;let lowerFalling=q(1);
 for(let j=1;2*j<=r;j++){
   let acc=mul(max(dual,crossLow,power(sp,2),mul(power(vmin,4),sub(q(31087,100000),div(mul(q(4811,100),high),N)))),dd[j-1]);
   for(let t=2;t<=j;t++){
     const base=mul(q(6519,100000),power(q(6519,31091),t-2));
     const loss=div(mul(2*t,q(212,10),power(lambda0,2*t-3),high),N);
     const low=mul(power(vmin,4*t),sub(base,loss));
     acc=add(acc,mul(max(power(sp,2*t),low),dd[j-t]));
   }
   dd[j]=div(acc,2*j);lowerFalling=mul(lowerFalling,q(maximumOrder*maximumOrder,(maximumOrder-2*j+1)*(maximumOrder-2*j+2)));
   lead=add(lead,mul(lowerFalling,dd[j]));
 }
 const normalized=down(sub(sub(lead,adverse),tail));
 check(le(0,normalized),"positive stochastic permanent");
 const endpoint=down(mul(normalized,explow(mul(low,sub(power(scaleLow,2),q(1,256))),5)));
 return {endpoint,normalized,adverse:up(adverse),tail,scaleLow,lam,traceC};
}

function verifyOddWitness(profile){
 const a=profile.values.map(BigInt),M=BigInt(a.length),n=400n,G=1000000n,round=1000000000000n;
 check(M===4096n,"odd test grid");let sum=0n,sumj=0n,num=0n,den=0n,mw=0n;
 // At s=(2i+1-M)/M, w=s-19s^3/10+21s^5/20 with common denominator T.
 const T=20n*M**5n;
 for(let i=0;i<a.length;i++){
   const I=BigInt(i),t=2n*I+1n-M,z=20n*t*M**4n-38n*t**3n*M**2n+21n*t**5n;
   num-=2n*z*(I*sum-sumj);sum+=z;sumj+=I*z;
   const d=T*T*a[i]*a[i];den+=(z*z*G*G*round+d-1n)/d;
   const az=z<0n?-z:z;if(az>mw)mw=az;
 }
 check(sum===0n&&le(add(q(mw,T),q(1,M)),q(3,10)),"odd test amplitude");
 const quad=add(q(1,M*M),q(1,n*n)),numLow=sub(q(num,M**3n*T*T),mul(10,quad)),
   denUp=div(add(q(den,round*M),mul(15,quad)),sub(1,q(26,100000)));
 check(le(q(754,100000),numLow)&&le(denUp,q(1546,100000)),"odd test uniform quotient");
 return {numeratorLowerRoundedDown:Math.floor(Number(numLow[0]*1000000000n/numLow[1]))/1e9,
           denominatorUpperRoundedUp:decimal(denUp)};
}

function sharpNatural(N){
 const n=N,r=34,sigma=q(31091,100000),four=q(6523,100000),lambda=q(506,1000);
 const root=sqrtup(sigma),scale=sqrtup(q(1,n)),c=[q(1)],p=[q(1)],dd=[q(1)];
 let fac=q(1),fall=q(1),sum=q(1);
 for(let k=1;k<=r;k++){
  let a=q(0),pow=q(1);for(let j=2;j<=k;j++){a=add(a,mul(root,pow,c[k-j]));pow=mul(pow,scale);}
  c[k]=div(a,k);p[k]=k%2?q(0):div(mul(root,p[k-2]),k);
  fac=mul(fac,k,q(n,n-k+1));fall=mul(fall,q(n,n-k+1));
  if(k%2===0){
   const h=k/2;let L=mul(sigma,dd[h-1]);for(let j=2;j<=h;j++)L=add(L,mul(four,power(lambda,2*j-4),dd[h-j]));
   dd[h]=div(L,k);sum=add(sum,add(mul(fac,sub(power(c[k],2),power(p[k],2))),mul(fall,dd[h])));
  }
 }
 const d=r+2,L=q(562,1000),tail=div(mul(q(272,100),q(219,100),sqrtup(d),power(L,d)),sub(1,mul(power(L,2),sqrtup(q(d+2,d)))));
 return {minimumOrder:N,H:decimal(add(sum,tail)),bound:add(sum,tail)};
}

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

function grams(a){
 const n=a.length,N=BigInt(n),T=N*SCALE*SCALE;
 function pref(f){const u=[0n];for(let i=0;i<n;i++)u.push(u[i]+f(a[i],BigInt(i)));return u;}
 const h=pref(x=>x),j=pref((x,i)=>x*i),u=pref(x=>x*x),v=pref((x,i)=>x*x*i),z=pref((x,i)=>x*x*i*i);
 const rows=a.map((x,k)=>{const i=BigInt(k);return x*(2n*(i*h[k]-j[k])+j[n]-i*h[n]);});
 const den=N*T;
 for(let i=0;i<n;i++){
  const err=rows[i]-den;check(a[i]===a[n-1-i]&&a[i]>=SCALE,"finite profile");
  check((err<0n?-err:err)*100000000n<=den,"residual");
 }
 const second=N*N*T*T-2n*T*rows.reduce((x,y)=>x+y,0n)+2n*(u[n]*z[n]-v[n]*v[n]);
 const table=Array.from({length:6},()=>Array(6).fill(0n));
 let fourth=0n;
 for(let k=0;k<n;k++){
  const K=BigInt(k),x=a[k],r=rows[k];
  const L=[1n,r,x,K*x,2n*x*(z[k]-K*v[k]),2n*x*(K*u[k]-v[k])],
    R=[N*T*T-T*r,-T,x*(z[n]-K*v[n]-2n*z[k]+2n*K*v[k]),x*(-v[n]+K*u[n]+2n*v[k]-2n*K*u[k]),x,K*x];
  let gram=0n,diag=0n;
  for(let i=0;i<6;i++){
   diag+=L[i]*R[i];for(let j=0;j<=i;j++){table[i][j]+=L[i]*L[j];gram+=(j===i?1n:2n)*R[i]*R[j]*table[i][j];}
  }
  fourth+=2n*gram-diag*diag;
 }
 return [q(second,N*N*T*T),q(fourth,N**4n*T**4n)];
}
function finiteGrams(){
 let mins=[q(1),q(1)],maxs=[q(0),q(0)];
 for(let n=400;n<500;n++){
   const g=grams(approximate(n));for(let j=0;j<2;j++){if(le(g[j],mins[j]))mins[j]=g[j];if(le(maxs[j],g[j]))maxs[j]=g[j];}
 }
 const scaleErr=mul(sub(power(q(1000001,1000000),2),1),q(100000001,100000000));
 const lows=mins.map((x,i)=>sub(x,mul(2*i+2,scaleErr))),highs=maxs.map((x,i)=>add(x,mul(2*i+2,scaleErr)));
 check(le(q(31087,100000),lows[0])&&le(highs[0],q(31091,100000))&&le(q(6519,100000),lows[1])&&le(highs[1],q(6523,100000)),"finite true moment enclosures");
 return {orders:[400,499],rawLower:mins.map(x=>Math.floor(Number(x[0]*1000000000n/x[1]))/1e9),rawUpper:maxs.map(decimal),
   trueSecondTrace:[".31087",".31091"],trueFourthTrace:[".06519",".06523"]};
}

function verify(profile){
 const finite=finiteGrams(),natural=verifyNaturalProfile(profile),oddTest=verifyOddWitness(profile),windows=[];
 for(const [N,r,raw,left,right,goal] of [[400,26,2982,15,150,1196000],[425,28,2970,15,165,1195400],[450,28,2944,15,183,1195148]]){
  const nat=sharpNatural(N);check(le(nat.bound,q(goal,1000000)),"paired natural upper");let worst=q(10),worstAt=0;
  for(let i=left;i<right;i++){
    const x=cell(N,r,q(raw,10000),q(i,1000),q(i+1,1000));
    check(le(q(goal,1000000),x.endpoint),"medium range "+N+" cell "+i);
    if(!le(worst,x.endpoint)){worst=x.endpoint;worstAt=i;}
  }
  windows.push({minimumOrder:N,maximumOrder:499,endpoints:[left+"/1000",right+"/1000"],cells:right-left,degree:r,
    worstLeftEndpoint:worstAt+"/1000",worstCapacityAdjustedLower:decimal(worst),naturalUpper:nat.H});
 }
 return {finite,natural,oddTest,windows};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
