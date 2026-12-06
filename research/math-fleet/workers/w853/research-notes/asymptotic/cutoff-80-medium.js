"use strict";
const fs = require("fs");
const {computeTail}=require("./angular-spectrum-tail-80");
const {refine}=require("./gram-even-resolvent");
const {bound:spectralTrial}=require("./signed-odd-temple-80");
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
const m=q(2544,1000),l=q(1083,1000),e=q(1097,1000),V0=q(3646,1000),lambda0=q(501,1000);
function cell(N,r,rawFloor,low,high){
 const rho=up(sqrtup(div(high,N))),dr=up(sqrtup(high)),ratio=up(cubert(div(high,N)));
 const minRow=down(sub(1,div(mul(q(294,100),high),N)));
 const maxRow=up(add(add(1,div(mul(10,high),N)),mul(2,m,e,q(656,1000),power(ratio,2))));
 const raw=down(sub(sub(q(38,100),mul(m,sqrtup(mul(2,V0)),rho)),div(mul(m,q(3923,1000),high),N)));
 const B=down(div(max(raw,rawFloor),maxRow)),R=up(div(maxRow,minRow)),den=sub(1,mul(R,sub(1,B)));
 check(le(q(1,100),den),"positive scale enclosure");
 const X=up(div(mul(R,B),den)),enclosure=refine(N,high,minRow,maxRow,down(div(1,sqrtup(mul(maxRow,X)))),up(sqrtup(div(X,minRow))),m,e,q(2917,1000),q(3923,1000),q(1643,100),q(391,1000),q(1724,1000),q(235,1000));
 const {vmin,vmax}=enclosure;check(enclosure.square!==null,"even scale interpolation");
 const M=mul(m,vmax),edge=mul(e,vmax),V=mul(V0,power(vmax,2)),width=sub(vmax,vmin);
 const scaleLow=mul(l,vmin);
 const tv=up(div(add(mul(power(vmax,3),q(2917,1000)),mul(2,power(M,2),edge,rho)),sub(1,mul(2,power(M,2),rho))));
 const grad=up(div(add(mul(power(vmax,3),q(3923,1000)),mul(2,power(M,2),edge,dr)),sub(1,mul(q(141422,100000),power(M,2),rho))));
 const t=max(sub(1,vmin),sub(vmax,1)),bs=down(mul(B,div(vmin,vmax))),v2=q(391,1000),av0=up(mul(div(vmax,minRow),add(div(add(mul(m,add(q(2917,1000),e)),power(m,2)),bs),div(power(m,2),2))));
 const deltaSq=min(mul(t,av0,high),enclosure.square),densitySq=div(deltaSq,low);
 const av=min(av0,div(sqrtup(mul(89,deltaSq)),low)),varV=min(div(power(width,2),4),div(deltaSq,N));
 const raw1=mul(m,add(q(2917,1000),e)),splus=add(mul(t,raw1),div(mul(maxRow,densitySq),2)),sminus=add(splus,div(power(m,2),2));
 const upp=mul(div(high,N),add(mul(4,add(mul(q(276,1000),splus),mul(q(115,1000),av))),mul(6,v2,power(vmax,2),densitySq)));
 const invFrobError=mul(div(high,N),add(mul(4,add(mul(q(276,1000),sminus),mul(q(115,1000),av))),div(mul(10,v2,densitySq),power(vmin,6))));
 const Xfro2=le(add(q(31120,100000),upp),mul(q(31120,100000),power(vmax,4)))?add(q(31120,100000),upp):mul(q(31120,100000),power(vmax,4));
 const tf=le(add(q(31120,100000),invFrobError),div(q(31120,100000),power(vmin,4)))?add(q(31120,100000),invFrobError):div(q(31120,100000),power(vmin,4));
 const sw=add(mul(2,splus),densitySq),spv=div(add(sw,mul(add(2,t),av)),2);
 const mass=min(power(vmax,2),add(1,div(mul(sw,high),N))),opx=min(mul(lambda0,power(vmax,2)),add(lambda0,div(mul(spv,high),N)));
 const dual=div(power(sub(q(31087,100000),div(mul(add(power(m,2),q(1643,100)),high),N)),2),tf);
 const four=up(mul(q(1643,100),power(vmax,4))),wm=mul(M,vmax),we=mul(edge,vmax),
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
 const errorSq=mul(power(m,2),power(add(2,t),2),deltaSq);
 const edgeErr=mul(e,add(2,t),t),lagErr=add(add(mul(2,power(edgeErr,2)),div(mul(add(wg,q(3923,1000)),add(wtv,q(2917,1000))),N)),div(mul(2,power(m,2),errorSq),N));
 const errorEnergy=div(sqrtup(mul(errorSq,lagErr)),N);
 const naturalEnergy=q(474298702,1000000000);
 sumsW=min(sumsW,power(add(sqrtup(naturalEnergy),sqrtup(errorEnergy)),2));
 const mixed=up(mul(high,power(add(sqrtup(sumsW),sqrtup(mul(lambda0,varV,sumsA))),2)));
 const change=up(mul(sqrtup(mul(2,q(1643,100))),power(vmax,2),rho)),lam=up(add(sqrtup(add(add(Xfro2,power(change,2)),mul(2,mixed))),varV));
 const traceC=up(add(add(mass,varV),mul(V,sqrtup(mul(2,high)))));
 const D=up(max(1,sub(add(mul(q(1724,1000),power(vmax,2)),mul(power(M,2),dr)),1)));
 const naturalDiff=max(sub(1,power(vmin,2)),sub(power(vmax,2),1));
 const oldRowSquare=up(power(add(add(sqrtup(q(391,1000)),mul(naturalDiff,sqrtup(q(1724,1000)))),mul(power(M,2),sqrtup(mul(2,high)),sqrtup(q(1,N)))),2));
 const Sbase=q(1724,1000),Rbase=q(391,1000),Kedge=mul(Sbase,power(vmax,2));
 const naturalRow=add(add(add(Rbase,mul(2,sub(vmax,1),Rbase)),div(mul(2,vmax,Sbase,sub(Sbase,1),av,high),N)),mul(power(naturalDiff,2),add(1,Rbase)));
 const slope=max(1,sub(mul(2,Kedge),1)),cut=mul(4,M,edge,max(0,sub(Kedge,1)),q(656,1000),power(ratio,2));
 const rawRow=add(add(naturalRow,div(mul(2,M,grad,slope,high),N)),add(cut,div(mul(2,power(M,4),high),N)));
 const dualSet=[{"z":25,"l":97,"h":101,"u":[435,351,346,462,867,2277,5877],"g":[355,276,265,347,628,1536,3789]},{"z":35,"l":97,"h":101,"u":[439,366,386,562,1119,3045,7925],"g":[360,288,294,418,805,2035,5073]},{"z":55,"l":96,"h":102,"u":[470,423,553,1288,3093,6190,18119],"g":[390,342,407,708,1534,3298,8664]},{"z":85,"l":95,"h":103,"u":[507,497,886,1942,4667,13666,36247],"g":[428,417,601,1197,2792,6658,17321]},{"z":120,"l":92,"h":104,"u":[554,631,1232,2688,6498,19083,50614],"g":[476,514,824,1724,4108,11033,28333]},{"z":140,"l":92,"h":104,"u":[562,695,1392,3088,7522,22155,58806],"g":[485,547,915,1967,4735,12700,32583]},{"z":140,"l":93,"h":103,"u":[536,631,1305,3037,7479,22109,58772],"g":[461,504,831,1816,4311,10385,27335]},{"z":150,"l":90,"h":106,"u":[634,851,1580,3377,10029,29578,147366],"g":[545,650,1109,2362,5909,16538,53294]}]; const chosen=dualSet.filter(c=>le(high,q(c.z,1000))&&le(q(c.l,100),vmin)&&le(vmax,q(c.h,100)));
 for(const rec of [{"z":32,"u":[426,328,297,382,783,1850,4590],"g":[347,265,250,314,526,1073,2412],"l":970,"h":1009},{"z":35,"u":[427,331,304,408,849,2017,5015],"g":[348,268,257,330,565,1165,2630],"l":969,"h":1009},{"z":40,"u":[434,340,321,453,960,2298,5724],"g":[355,277,271,360,632,1319,2995],"l":965,"h":1011},{"z":45,"u":[438,347,336,498,1071,2577,6434],"g":[359,284,285,389,697,1473,3359],"l":962,"h":1012},{"z":50,"u":[445,356,353,543,1183,2857,7143],"g":[365,292,299,418,763,1627,3724],"l":959,"h":1014},{"z":60,"u":[456,372,385,633,1406,3417,8562],"g":[376,307,327,477,896,1935,4454],"l":952,"h":1017},{"z":75,"u":[473,398,437,770,1741,4258,10691],"g":[393,331,370,566,1095,2397,5549],"l":943,"h":1022}])if(le(high,q(rec.z,1000))&&le(q(rec.l,1000),vmin)&&le(vmax,q(rec.h,1000)))chosen.push(rec);
 const rowSquare=up(chosen.reduce((v,c)=>min(v,q(c.u[0],1000)),min(oldRowSquare,rawRow)));
 const gF=sqrtup(div(mul(2,q(1643,100),high),N)),gV=sqrtup(div(mul(q(391,1000),deltaSq),N));
 const v4err=mul(add(2,naturalDiff),add(2,t),gV);
 const Fsigned=up(add(sqrtup(add(add(Xfro2,power(change,2)),add(div(mul(2,q(333,100),high),N),mul(2,v4err,gF)))),varV));
 const finiteF=chosen.reduce((v,c)=>min(v,sqrtup(q(c.g[0],1000))),min(lam,Fsigned)); const h=max(finiteF,div(rowSquare,D));
 const cross=up(add(add(mul(V,power(M,2)),mul(2,power(M,3),tv)),add(mul(power(M,2),power(edge,2)),mul(M,add(tv,edge)))));
 const crossLow=down(sub(sub(mul(q(30985,100000),power(vmin,4)),mul(2,power(vmax,2),lambda0,varV)),div(mul(2,cross,high),N)));

 const x=opx,z=mul(sqrtup(q(25587,1000)),power(vmax,2),rho),signedOp=mul(sqrtup(q(25550,1000)),power(vmax,2),rho);
 const topOdd=min(mul(lambda0,power(vmax,2)),add(lambda0,div(mul(1,spv,high),N)));
 const topEven=min(mul(q(235,1000),power(vmax,2)),add(q(235,1000),div(mul(spv,high),N)));
 const mixOdd=up(mul(high,power(add(sqrtup(q(254770903,1000000000)),sqrtup(errorEnergy)),2)));
 const mixEven=up(mul(high,power(add(add(sqrtup(q(222797455,1000000000)),sqrtup(errorEnergy)),sqrtup(mul(q(235,1000),varV,sumsA))),2)));
 const block=(x,mix)=>div(add(add(x,z),sqrtup(add(power(sub(x,z),2),mul(4,mix)))),2);
 const oldEta=min(h,up(add(varV,block(x,mixed))));
 const evenCap=up(add(varV,block(topEven,mixEven)));
 const eig=spectralTrial(N,high,vmin,vmax,deltaSq,splus,sminus,signedOp,evenCap);
 const eta0=min(oldEta,up(max(block(topOdd,mixOdd),evenCap)));const eta=eig.high?min(eta0,eig.high):eta0;
 const xiSound=eig.high?min(eta,max(eig.rest,signedOp,evenCap)):eta, restSquare=max(0,sub(power(finiteF,2),power(eig.low,2)));
 const dratio=div(power(h,2),power(eta,2)),R0=max(1,sub(mul(q(1724,1000),power(vmax,2)),1)),
   reg=up(add(sqrtup(q(391,1000)),mul(naturalDiff,sqrtup(q(1724,1000))))),
   n2=up(mul(power(M,2),sqrtup(div(mul(2,high),N)))), dE=up(mul(power(M,2),dr)), supLong=div(rowSquare,eta);
 const peak=max(R0,sub(mul(q(3454057939,1000000000),power(vmax,2)),1)), deltaAmp=min(dE,sub(peak,R0));
 const moments=[q(0),q(0),eta];
 function binom(k,j){let t=1n;for(let i=0;i<j;i++)t=t*BigInt(k-i)/BigInt(i+1);return t;}
 for(let j=3;j<=r;j++){
   let a=add(mul(power(reg,2),power(R0,j-2)),mul(j,reg,n2,power(R0,j-2)));
   for(let u=2;u<=j;u++)a=add(a,mul(binom(j,u),power(R0,j-u),power(n2,2),power(deltaAmp,u-2)));
   if(j<=24 && le(q(93,100),vmin) && le(vmax,q(105,100))){
  const regular=q([0,0,0,45245,37492,31659,27141,23573,20710,18379,16458,14857,13512,12372,11399,10564,9861,9382,8972,8616,8326,8066,7832,7618,7420][j],100000),curvature=q([0,0,0,30518,61036,138751,402982,1174822,3434519,10056636,29471587,86404956,253376088,743084207,2179379356,6392027893,18747782891,54987482675,161279464678,473036828004,1387430226414,4069373061679,11935591229696,35007444199959,102677879814753][j],100);
  const Rneg=max(0,sub(Kedge,1)),Cp=max(1,mul(power(Rneg,j-2),sub(mul(j,Kedge),1)));
  const lin=add(div(mul(j,M,grad,Cp,high),N),mul(2,j,M,edge,power(Rneg,j-1),q(656,1000),power(ratio,2)));
  a=min(a,add(add(regular,lin),div(mul(curvature,high),N)));
 }for(const c of chosen)for(let k=2;k<=Math.min(8,j);k++)a=min(a,mul(q(c.u[k-2],1000),power(peak,j-k)));
 const long=mul(rowSquare,power(supLong,j-2)),loop=mul(power(div(power(h,2),eta),2),power(supLong,j-2));
   moments[j]=up(sqrtup(max(a,long,loop)));
 }
 const c=[q(1)],p=[q(1)],infl=[q(1)],blocks=[q(0)];let adverse=q(0),factor=q(1),nf=q(1);const deficit=[[q(1),q(0),q(0)]],marks=[q(0)],pairs=[q(1)],oldBlocks=[q(0)],invN=q(1,N);
 const inv=up(sqrtup(q(1,N)));
 for(let k=1;k<=r;k++){
   let a=q(0);for(let j=2;j<=k;j++)a=add(a,mul(moments[j],power(inv,j-2),c[k-j]));
   c[k]=div(a,k);p[k]=k%2?q(0):div(mul(eta,p[k-2]),k);
   deficit[k]=[q(0),q(0),q(0)];for(let t=0;t<=2;t++){let v=q(0);for(let l=2;l<=Math.min(k,t+2);l++)v=add(v,mul(moments[l],power(inv,l-2),deficit[k-l][t-l+2]));deficit[k][t]=div(v,k);}
   factor=mul(factor,k);nf=mul(nf,q(N,N-k+1));oldBlocks[k]=mul(factor,sub(power(c[k],2),power(p[k],2)));
   blocks[k]=sub(oldBlocks[k],mul(factor,add(mul(2,p[k],deficit[k][2]),power(deficit[k][1],2))));
   let mark=q(0);const f2=power(finiteF,2),positive=k%2===0;
   for(let a=2;a<=k;a+=2){for(let b=2;a+b<=k;b+=2){
    if(a+b===k&&a<=b)mark=add(mark,mul(q(3,a===b?2:1),rowSquare,f2,power(eta,k-4),invN));
    const v=k-a-b;if(v>=1)mark=add(mark,mul(q(1,4),power(rowSquare,2),power(eta,a+b-4),power(evenCap,v),invN));
   }}
   for(let a=1;a<=k;a++){for(let b=1;a+b<k;b++){const d=k-a-b;if(a%2!==b%2||a%2!==d%2)continue;
    const trF=z=>sqrtup(min(mul(f2,power(eta,2*z-2)),add(power(eta,2*z),mul(restSquare,power(xiSound,2*z-2)))));let th=k===3?mul(min(q(1,2),f2),sub(1,min(q(1,2),f2))):mul(rowSquare,f2,power(eta,k-4));for(const [l,j,t] of [[a,b,d],[b,d,a],[d,a,b]])if(l>=2)th=min(th,mul(rowSquare,power(eta,l-2),trF(j),trF(t)));mark=add(mark,mul(q(2,3),th,invN));}}
   marks[k]=mark;
   if(k%2===0){const h=k/2;let w=q(0);for(let j=1;j<=h;j++){const tr=min(mul(f2,power(eta,2*j-2)),add(power(eta,2*j),mul(restSquare,power(xiSound,2*j-2))));w=add(w,mul(tr,pairs[h-j]));}pairs[h]=div(w,k);}
   if(k%2===0){const j=k/2;let coeff=q(0);for(let l=1;l<=j;l++){const orig=mul(sub(power(h,2),power(eta,2)),power(eta,2*l-2));const better=mul(restSquare,power(xiSound,2*l-2));coeff=add(coeff,mul(min(orig,better),infl[j-l]));}infl[j]=div(coeff,2*j);}
   let ec=q(0);for(let j=0;2*j<=k;j++)ec=add(ec,mul(infl[j],blocks[k-2*j]));
   for(let j=0;2*j<=k;j++)ec=add(ec,mul(pairs[j],marks[k-2*j]));
   let orig=q(0);for(let j=0;2*j<=k;j++)orig=add(orig,mul(infl[j],oldBlocks[k-2*j]));ec=min(ec,orig);
   if(k===3){const vv=min(q(1,2),power(finiteF,2));ec=min(ec,div(mul(q(2,3),vv,sub(1,vv)),N));}
 if(k===4)ec=min(ec,div(mul(q(3,2),rowSquare,power(finiteF,2)),N));
 if(k===5){
 const F2=power(finiteF,2), rowProduct=div(mul(eta,power(rowSquare,2)),4), chain=mul(2,eta,rowSquare,F2);
 const sh=add(add(rowProduct,chain),div(power(F2,2),3));
 const fem=add(div(sh,N),add(div(mul(8,peak,rowSquare,F2),N*N),div(mul(q(24,5),F2),N*N*N)));
 ec=min(ec,fem);
 }
 adverse=add(adverse,mul(nf,ec));
 }
 const first=r+1,beta=max(1,div(power(finiteF,2),power(eta,2)));
 let wb=q(1);for(let j=0;j<first;j++)wb=mul(wb,div(add(beta,j),j+1));
 const geometric=mul(eta,div(add(first,beta),first+1),q(1));
 check(le(geometric,q(99,100)),"geometric tail");
 const oldTail=up(div(mul(q(1751,1000),wb,power(eta,first),expup(max(0,sub(div(traceC,eta),beta)),24)),sub(1,geometric)));
 const stricter=computeTail(N,r,eta,xiSound,power(finiteF,2),eig.low,traceC),tail=stricter?min(stricter,oldTail):oldTail;
 const sp=max(eig.low,down(mul(power(vmin,2),div(sub(q(754,100000),div(mul(q(69,100),high),N)),q(1546,100000)))));
 check(le(0,sp),"positive odd spectral witness");
 const bCross=add(q(31087,100000),mul(-1,add(add(mul(2,add(div(mul(q(31120,100000),sminus,high),N),mul(q(8,100),sqrtup(div(deltaSq,N))))),mul(lambda0,varV)),add(div(mul(q(178,10),high),N),mul(add(2,t),gV,gF)))));
 const tpLower=le(0,bCross)?div(power(bCross,2),q(31120,100000)):q(0);
 const dd=[q(1)];let lead=q(1);const maximumOrder=89;let lowerFalling=q(1);
 for(let j=1;2*j<=r;j++){
   let acc=mul(max(dual,tpLower,crossLow,power(sp,2),mul(power(vmin,4),sub(q(31087,100000),div(mul(q(4811,100),high),N)))),dd[j-1]);
   for(let t=2;t<=j;t++){
     const base=mul(q(6519,100000),power(q(6519,31120),t-2));
     const loss=div(mul(2*t,q(212,10),power(lambda0,2*t-3),high),N);
     const low=mul(power(vmin,4*t),sub(base,loss));
     acc=add(acc,mul(max(power(sp,2*t),low),dd[j-t]));
   }
   dd[j]=div(acc,2*j);lowerFalling=mul(lowerFalling,q(maximumOrder*maximumOrder,(maximumOrder-2*j+1)*(maximumOrder-2*j+2)));
   lead=add(lead,mul(lowerFalling,dd[j]));
 }
 const normalized=down(sub(sub(lead,adverse),tail));
 check(le(0,normalized),"positive stochastic permanent");
 const gain=max(power(scaleLow,2),le(q(100,1000),low)?q(1402,1000):le(q(70,1000),low)?q(1387,1000):le(q(45,1000),low)?q(1371,1000):le(q(25,1000),low)?q(1346,1000):le(q(12,1000),low)?q(1320,1000):le(q(5,1000),low)?q(1295,1000):le(q(2,1000),low)?q(1274,1000):q(0));
 const endpoint=down(mul(normalized,explow(mul(low,sub(gain,q(1,256))),5)));
 return {dd,endpoint,normalized,adverse:up(adverse),tail,scaleLow,lam,traceC,eta,peak,deltaAmp,vmin,vmax};
}



function verify(table,duals,prices){
 const coarse=[{"z":25,"l":97,"h":101,"u":[435,351,346,462,867,2277,5877],"g":[355,276,265,347,628,1536,3789]},{"z":35,"l":97,"h":101,"u":[439,366,386,562,1119,3045,7925],"g":[360,288,294,418,805,2035,5073]},{"z":55,"l":96,"h":102,"u":[470,423,553,1288,3093,6190,18119],"g":[390,342,407,708,1534,3298,8664]},{"z":85,"l":95,"h":103,"u":[507,497,886,1942,4667,13666,36247],"g":[428,417,601,1197,2792,6658,17321]},{"z":120,"l":92,"h":104,"u":[554,631,1232,2688,6498,19083,50614],"g":[476,514,824,1724,4108,11033,28333]},{"z":140,"l":92,"h":104,"u":[562,695,1392,3088,7522,22155,58806],"g":[485,547,915,1967,4735,12700,32583]},{"z":140,"l":93,"h":103,"u":[536,631,1305,3037,7479,22109,58772],"g":[461,504,831,1816,4311,10385,27335]},{"z":150,"l":90,"h":106,"u":[634,851,1580,3377,10029,29578,147366],"g":[545,650,1109,2362,5909,16538,53294]}],fine=[{"z":32,"u":[426,328,297,382,783,1850,4590],"g":[347,265,250,314,526,1073,2412],"l":970,"h":1009},{"z":35,"u":[427,331,304,408,849,2017,5015],"g":[348,268,257,330,565,1165,2630],"l":969,"h":1009},{"z":40,"u":[434,340,321,453,960,2298,5724],"g":[355,277,271,360,632,1319,2995],"l":965,"h":1011},{"z":45,"u":[438,347,336,498,1071,2577,6434],"g":[359,284,285,389,697,1473,3359],"l":962,"h":1012},{"z":50,"u":[445,356,353,543,1183,2857,7143],"g":[365,292,299,418,763,1627,3724],"l":959,"h":1014},{"z":60,"u":[456,372,385,633,1406,3417,8562],"g":[376,307,327,477,896,1935,4454],"l":952,"h":1017},{"z":75,"u":[473,398,437,770,1741,4258,10691],"g":[393,331,370,566,1095,2397,5549],"l":943,"h":1022}];
 for(const [i,e] of coarse.entries()){
 const a=duals[i];check(a.order[0]===80&&a.order[1]===89&&a.scaleHundredths[0]===e.l&&a.scaleHundredths[1]===e.h&&a.unit===1000&&a.displacementMaximum===e.z+"/1000","assignment input");for(let j=0;j<7;j++)check(a.upper[j]<=e.u[j]&&a.globalUpper[j]<=e.g[j],"assignment moment");}
 for(const e of fine){const a=prices.find(v=>v.z===e.z);check(a&&a.order[0]===80&&a.order[1]===89&&a.scales[0]===e.l&&a.scales[1]===e.h,"discrete price input");for(let j=0;j<7;j++)check(a.upper[j]<=e.u[j]&&a.globalUpper[j]<=e.g[j],"discrete price moment");}
 const ref={"first":80,"last":89,"scaleBounds":[".93","1.05"],"displacementUpper":".16","binCount":64,"tableUnit":"100000","curvatureUnit":"100","regular":[0,0,0,45245,37492,31659,27141,23573,20710,18379,16458,14857,13512,12372,11399,10564,9861,9382,8972,8616,8326,8066,7832,7618,7420],"curvature":[0,0,0,30518,61036,138751,402982,1174822,3434519,10056636,29471587,86404956,253376088,743084207,2179379356,6392027893,18747782891,54987482675,161279464678,473036828004,1387430226414,4069373061679,11935591229696,35007444199959,102677879814753]};check(table.first===80&&table.last===89&&table.tableUnit==="100000"&&table.curvatureUnit==="100","transport input");for(let j=3;j<=24;j++)check(table.regular[j]<=ref.regular[j]&&table.curvature[j]<=ref.curvature[j],"transport moment");
 return run();
}
function run(){
 const N=80,goal=q(119241,100000),breaks=[3500,4000,4500,5000,5500,6000,7000,7500];let i=3300,count=0,worst=q(10),where=0;
 while(i<7500){let hi=Math.min(i+(i<3600?10:30),...breaks.filter(v=>v>i)),best=null;
 for(;;){for(const r of [12,14,16,18,10]){
   const o=cell(N,r,q(119365737,1000000000),q(i,100000),q(hi,100000));if(!best||le(best.endpoint,o.endpoint))best=o;if(le(goal,best.endpoint))break;}
  if(le(goal,best.endpoint)||hi-i<=1)break;hi=i+Math.ceil((hi-i)/2);best=null;}
 check(le(goal,best.endpoint),"direct comparison "+i+" "+decimal(best.endpoint));if(le(best.endpoint,worst)){worst=best.endpoint;where=i;}i=hi;count++;
 }return {orders:[80,89],interval:[".033",".075"],cells:count,leastAdjusted:decimal(worst),worstCell:where+"/100000"};
}
module.exports={verify,run,cell,q,decimal,le};
