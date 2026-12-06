"use strict";
const fs = require("fs");
const {refine}=require("./gram-even-resolvent");
const {bounds:colored}=require("./all-mixed-bivariate-wick");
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

const unit=10000000n;
function up(x){x=q(x);return q((x[0]*unit+x[1]-1n)/x[1],unit);}
function down(x){x=q(x);return q(x[0]*unit/x[1],unit);}
function cubert(x){x=q(x);let a=0n,b=unit;while(b**3n*x[1]<x[0]*unit**3n)b*=2n;
 while(b-a>1n){const v=(a+b)/2n;if(v**3n*x[1]<x[0]*unit**3n)a=v;else b=v;}return q(b,unit);}
function max(...xs){return xs.map(x=>q(x)).reduce((a,b)=>le(a,b)?b:a);}
function explow(x,k){let a=q(1),b=a;for(let i=1;i<=k;i++){a=div(mul(a,x),i);b=add(b,a);}return b;}
function expup(x,k){const a=div(mul(power(x,k+1)),Array.from({length:k+1},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n));return up(add(explow(x,k),div(a,sub(1,div(x,k+2)))));}

const degreeCaps=[1000000,0,505618,689480,401206,691138,871017,1387550,1347138,1312510,1286941,1265965,1248400,1235414,1223127,1211026,1203520,1193708,1187641,1180707,1176620,1170974,1167719,1163219,1160588,1156505,1154152,1151000,1149335,1145346,1143794,1142478,1140435,1139771,1139548,1136591,1135795,1135547,1134722,1133467,1131337,1133860,1131368,1132743,1132959,1133237,1132959,1132125,1132743,1133860,1131368,1133467,1134722,1135547,1135795,1135339,1139548,1138092,1140435,1142478,1143794,1144436,1149335,1148311,1151596,1154152,1160588,1161041,1165658,1169029,1176620,1177302,1187641,1190710,1203520,1208412,1223127,1235414,1244349,1263142,1284364,1307994,1347138,1387550,1441949,1514281,1595962,1674531,1738767,1738983,1739195,1739402,1734431,1734629,1734823,1735012,1735198,1735380,1704880,1000000];
function onCircle(low,high,rawRadius,allColors=false,frac=100){
 const N=90,r=20,m=q(2544,1000),e=q(1095,1000),l=q(10836,10000),v0=q(3646,1000),lam0=q(501,1000),sig=q(31120,100000),r0=q(391,1000);
 const rho=up(sqrtup(div(high,N))),dr=up(sqrtup(high)),ratio=up(cubert(div(high,N)));
 const minRow=down(sub(1,div(mul(q(294,100),high),N))),maxRow=up(add(add(1,div(mul(10,high),N)),mul(2,m,e,q(656,1000),power(ratio,2))));
 const raw=max(q(245970491,1000000000),down(sub(sub(q(38,100),mul(m,sqrtup(mul(2,v0)),rho)),div(mul(m,q(3923,1000),high),N))));
 const B=down(div(raw,maxRow)),R=up(div(maxRow,minRow)),d=sub(1,mul(R,sub(1,B)));
 check(le(q(1,100),d),"positive static enclosure");
 const X=up(div(mul(R,B),d)),enclosure=refine(N,high,minRow,maxRow,down(div(1,sqrtup(mul(maxRow,X)))),up(sqrtup(div(X,minRow))),m,e,q(2917,1000),q(3923,1000),q(1643,100),q(391,1000),q(1724,1000),q(235,1000));
 const {vmin,vmax}=enclosure;check(enclosure.square!==null,"even scaling");
 const t=max(sub(1,vmin),sub(vmax,1)),dv=max(sub(1,power(vmin,2)),sub(power(vmax,2),1)),gamma=min(div(power(sub(vmax,vmin),2),4),div(enclosure.square,N));
 const M=mul(m,vmax),edge=mul(e,vmax),V=mul(v0,power(vmax,2)),scale=mul(l,vmin);
 const W=up(div(add(mul(power(vmax,3),q(2917,1000)),mul(2,power(M,2),edge,rho)),sub(1,mul(2,power(M,2),rho))));
 const radius=rawRadius<0?q(-rawRadius,100):down(div(q(rawRadius,100),dr));check(le(q(10001,10000),radius),"complex radius");
 const tv=add(mul(2,t),power(t,2)),sqr=sqrtup(sig);
 const dark=mul(power(M,2),sqrtup(div(mul(2,high),N))),absolute=mul(sqrtup(mul(2,q(1643,100))),power(vmax,2),rho);
 const Fc0=up(add(sqr,mul(radius,add(add(mul(sqr,tv),gamma),dark)))),
         eta0=up(add(lam0,mul(radius,add(add(mul(lam0,tv),gamma),dark)))),
         oldFm=up(add(sqr,mul(radius,add(add(mul(sqr,tv),gamma),absolute)))),
         oldOp=up(add(lam0,mul(radius,add(add(mul(lam0,tv),gamma),absolute)))),
         trace=up(add(1,mul(radius,add(add(tv,gamma),mul(V,sqrtup(mul(2,high)))))));
 const W0=add(add(mul(2,power(M,2)),mul(M,W)),mul(35,power(vmax,2)));let fw=q(0);
 function min(a,b){return le(a,b)?a:b;}
 for(let j=1;j<=N;j++){const it=min(mul(4,V),mul(q(j,N),W0));fw=add(fw,up(mul(q(32,25*(4*j*j-1)),it)));}
 fw=add(fw,mul(q(16,25*(2*N+1)),4,V));
 const grad=up(div(add(mul(power(vmax,3),q(3923,1000)),mul(2,power(M,2),edge,dr)),sub(1,mul(q(141422,100000),power(M,2),rho))));
 const ov=down(mul(B,div(vmin,vmax)));
 const Av=up(mul(div(vmax,minRow),add(div(add(mul(m,add(q(2917,1000),e)),power(m,2)),ov),div(power(m,2),2))));
 const errorSq=mul(power(m,2),min(enclosure.square,mul(t,Av,high))),edgeErr=mul(e,t);
 const lag=add(add(mul(2,power(edgeErr,2)),div(mul(add(grad,q(3923,1000)),add(W,q(2917,1000))),N)),div(mul(2,power(m,2),errorSq),N));
 const errorEnergy=div(sqrtup(mul(errorSq,lag)),N);
 fw=min(fw,power(add(sqrtup(q(431382677,1000000000)),sqrtup(errorEnergy)),2));
 const fz=mul(radius,absolute),mixed=mul(radius,high,fw);
 const Fm=min(oldFm,up(add(sqrtup(add(add(sig,power(fz,2)),mul(2,mixed))),mul(radius,add(mul(sqr,tv),gamma)))));
 const fop=mul(radius,power(vmax,2),sqrtup(mul(q(25587,1000),div(high,N))));
 const opBlock=(p,m)=>div(add(add(p,fop),sqrtup(add(power(sub(p,fop),2),mul(4,m)))),2);
 const Jodd=power(add(sqrtup(q(231215398,1000000000)),sqrtup(errorEnergy)),2),Jeven=power(add(sqrtup(q(202961642,1000000000)),sqrtup(errorEnergy)),2);
 const opOdd=add(opBlock(lam0,mul(radius,high,Jodd)),mul(radius,lam0,tv));
 const opEven=add(opBlock(q(235,1000),mul(radius,high,Jeven)),mul(radius,add(mul(q(235,1000),tv),gamma)));
 const op=min(oldOp,up(min(add(opBlock(lam0,mixed),mul(radius,add(mul(lam0,tv),gamma))),max(opOdd,opEven))));
 const Fc=min(Fc0,Fm),eta=min(eta0,op);
 const regular=up(add(1,mul(radius,dv,q(1724,1000)))),
   rowReg=up(add(sqrtup(r0),mul(radius,dv,sqrtup(q(1724,1000))))),
   rowErr=up(mul(radius,dark)),maxErr=up(mul(radius,power(M,2),dr)),
   rowSquare=up(power(add(rowReg,rowErr),2)),supLong=div(rowSquare,eta),moments=[q(0),q(0),eta];
 function binom(k,j){let v=1n;for(let i=0;i<j;i++)v=v*BigInt(k-i)/BigInt(i+1);return v;}
 for(let j=3;j<=r;j++){
  let a=add(mul(power(rowReg,2),power(regular,j-2)),mul(j,rowReg,rowErr,power(regular,j-2)));
  for(let i=2;i<=j;i++)a=add(a,mul(binom(j,i),power(regular,j-i),power(rowErr,2),power(maxErr,i-2)));
  const long=mul(rowSquare,power(supLong,j-2)),loop=mul(power(div(power(Fc,2),eta),2),power(supLong,j-2));
  moments[j]=up(sqrtup(max(a,long,loop)));
 }
 const inflate=div(power(Fc,2),power(eta,2));check(le(1,inflate),"cycle inflation");
 const inv=up(sqrtup(q(1,N))),c=[q(1)],p=[q(1)],blocks=[q(0)],inf=[q(1)];
 const pieces=[];let fac=q(1),nf=q(1);
 for(let k=1;k<=r;k++){
  let a=q(0);for(let j=2;j<=k;j++)a=add(a,mul(moments[j],power(inv,j-2),c[k-j]));
  c[k]=div(a,k);p[k]=k%2?q(0):div(mul(eta,p[k-2]),k);fac=mul(fac,k);nf=mul(nf,q(N,N-k+1));
  blocks[k]=mul(fac,sub(power(c[k],2),power(p[k],2)));
  if(k%2===0){const j=k/2;inf[j]=div(mul(inf[j-1],power(eta,2),add(j-1,div(sub(inflate,1),2))),j);}
  let u=q(0);for(let j=0;2*j<=k;j++)u=add(u,mul(inf[j],blocks[k-2*j]));
  pieces[k]=k>=5?div(mul(nf,u),mul(radius,sub(radius,1),low,q(1191,1000))):q(0);
 }
 const kfac=degreeCaps,lim=99,ss=10n**30n;
 const fixed=v=>(v[0]*ss+v[1]-1n)/v[1],step=(a,b)=>(a*b+ss-1n)/ss;
 const opFixed=fixed(op),tau=fixed(power(Fm,2));let opk=ss;const powers=[0n,fixed(trace)],complete=[ss],indiv=[];
 for(let i=2;i<=lim;i++){powers[i]=step(tau,opk);opk=step(opk,opFixed);}
 let tail=q(0);
 for(let k=1;k<=lim;k++){let h=0n;for(let j=1;j<=k;j++)h+=powers[j]*complete[k-j];const den=BigInt(k)*ss;complete[k]=(h+den-1n)/den;
  const v=q(BigInt(kfac[k])*complete[k],1000000n*ss);if(k>r)tail=add(tail,v);else if(k>=5)indiv[k]=div(v,mul(radius,radius,low,q(1191,1000)));}
 for(let k=5;k<=r;k++)pieces[k]=min(pieces[k],indiv[k]);
 const alpha=mul(t,q(frac,100));
 const blockF=add(add(sqrtup(add(add(mul(power(alpha,2),sig),power(absolute,2)),mul(2,alpha,high,fw))),div(mul(add(1,div(1,alpha)),enclosure.square),N)),gamma);
 const changeF=frac===100?min(blockF,add(add(mul(sqrtup(sig),tv),gamma),absolute)):blockF,changeF2=power(changeF,2);
 const dEntry=add(mul(dv,q(1724,1000)),mul(power(M,2),dr)),rowD=power(add(mul(dv,sqrtup(q(1724,1000))),dark),2);
 const f3=mul(q(N,N-1),q(N,N-2)),f4=mul(f3,q(N,N-3));
 const realF2=min(changeF2,power(add(add(mul(add(2,t),sqrtup(div(mul(r0,enclosure.square),N))),absolute),gamma),2));
 const rem3=div(mul(f3,add(2,mul(q(2,3),dEntry)),realF2),N);
 const rem4=div(mul(q(3,2),f4,add(add(mul(6,r0),mul(4,sqrtup(mul(r0,rowD)))),rowD),realF2),N);
 const normBound=sqrtup(enclosure.square),quadratic=div(mul(q(6,1000),enclosure.square),low);
 const deriv=up(add(quadratic,div(add(q(44,100),add(mul(q(15,100),normBound),mul(q(36,100),enclosure.square))),2)));
 const floor=le(q(12,1000),low)?q(1303,1000):le(q(5,1000),low)?q(1278,1000):le(q(2,1000),low)?q(1256,1000):q(0);
 const budget=down(sub(max(power(scale,2),floor),q(1,256)));
 if(rawRadius===24){
  const scaleDiagonal=add(alpha,mul(add(1,div(1,alpha)),power(add(t,sqrtup(div(mul(lam0,enclosure.square),N))),2)));
  const fourierDiagonal=power(add(mul(M,sqrtup(sqrtup(mul(2,high)))),sqrtup(absolute)),2);
  const diagonal=add(add(scaleDiagonal,power(sub(vmax,vmin),2)),fourierDiagonal);
  const cMix=add(add(mul(alpha,sig),div(mul(add(1,div(1,alpha)),lam0,enclosure.square),N)),add(mul(lam0,gamma),mul(high,fw)));
  const two=colored(N,r,changeF,diagonal,sig,cMix,allColors?1:2);
  if(allColors)return two;
  for(let k=5;k<=r;k++)pieces[k]=min(pieces[k],div(two[k],mul(low,q(1191,1000))));
 }
 return {pieces,rt:div(tail,mul(radius,radius,low,q(1191,1000))),early:div(add(rem3,rem4),mul(low,q(1191,1000))),deriv,budget};
}
function verify(){
 const baseline=q(1191,1000),r=20,circles=[-101,-110,-125,24,30,38,50];let lo=1000,limit=3200000,worst=q(10),where=0,count=0,data=null;
 while(lo<limit){
   const percent=lo<200000?1040:lo<700000?1020:1010;
   const hi=Math.min(lo<400000?400000:limit,Math.floor((lo*percent+999)/1000)),a=q(lo,100000000),b=q(hi,100000000);
   let best=null,tail=null,early=null,deriv=null,budget=null;
   for(const [p,frac] of [...circles.map(p=>[p,100]),[24,20],[24,45]]){
     const v=onCircle(a,b,p,false,frac);
     if(!best){best=v.pieces.slice();tail=v.rt;}else{
       for(let k=5;k<=r;k++)if(le(v.pieces[k],best[k]))best[k]=v.pieces[k];if(le(v.rt,tail))tail=v.rt;
     }
     if(!early||le(v.early,early))early=v.early;deriv=v.deriv;budget=v.budget;
   }
   let rem=add(early,tail);for(let k=5;k<=r;k++)rem=add(rem,best[k]);
   const loss=add(deriv,rem);check(le(q(1,2),sub(1,mul(loss,b))),"log denominator");
   const logloss=up(div(loss,sub(1,mul(loss,b)))),gap=down(sub(budget,logloss));check(le(q(1,100000),gap),"combined small cell "+lo);
   if(le(gap,worst)){worst=gap;where=lo;data={gap:decimal(gap),derivative:decimal(deriv),remainder:decimal(rem),logloss:decimal(logloss),budget:decimal(budget)};}
   count++;lo=hi;
 }
 return {orders:[90,99],displacement:[".000010",".032"],cells:count,cutoff:r,circleNumerators:circles,naturalStochasticLower:decimal(baseline),worstLeft:where+"/100000000",worst:data};
}
module.exports={verify,onCircle,degreeCaps};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));