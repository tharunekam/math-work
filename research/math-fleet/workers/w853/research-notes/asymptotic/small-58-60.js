"use strict";
const fs = require("fs");
const {refine}=require("./gram-even-resolvent-51");
const {bounds:colored}=require("./mixed-interface-wick");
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

function onCircle(low,high,rawRadius,allColors=false,frac=100,zcap=9999){
 const N=58,r=18,m=q(2544,1000),e=q(1104,1000),l=q(10836,10000),v0=q(3646,1000),lam0=q(501,1000),sig=q(31138,100000),r0=q(391,1000);
 const rho=up(sqrtup(div(high,N))),dr=up(sqrtup(high)),ratio=up(cubert(div(high,N)));
 const minRow=down(sub(1,div(mul(q(294,100),high),N))),maxRow=up(add(add(1,div(mul(10,high),N)),mul(2,m,e,q(656,1000),power(ratio,2))));
 const raw=max(q(189813014,1000000000),down(sub(sub(q(38,100),mul(m,sqrtup(mul(2,v0)),rho)),div(mul(m,q(3923,1000),high),N))));
 const B=down(div(raw,maxRow)),R=up(div(maxRow,minRow)),d=sub(1,mul(R,sub(1,B)));
 check(le(q(1,100),d),"positive static enclosure");
 const X=up(div(mul(R,B),d)),enclosure=refine(N,high,minRow,maxRow,down(div(1,sqrtup(mul(maxRow,X)))),up(sqrtup(div(X,minRow))),m,e,q(29202,10000),q(3923,1000),q(1643,100),q(391,1000),q(1724,1000),q(235,1000));
 const {vmin,vmax}=enclosure;check(enclosure.square!==null,"even scaling");
 const t=max(sub(1,vmin),sub(vmax,1)),dv=max(sub(1,power(vmin,2)),sub(power(vmax,2),1)),gamma=min(div(power(sub(vmax,vmin),2),4),div(enclosure.square,N));
 const M=mul(m,vmax),edge=mul(e,vmax),V=mul(v0,power(vmax,2)),scale=mul(l,vmin);
 const W=up(div(add(mul(power(vmax,3),q(29202,10000)),mul(2,power(M,2),edge,rho)),sub(1,mul(2,power(M,2),rho))));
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
 const Av=up(mul(div(vmax,minRow),add(div(add(mul(m,add(q(29202,10000),e)),power(m,2)),ov),div(power(m,2),2))));
 const errorSq=mul(power(m,2),min(enclosure.square,mul(t,Av,high))),edgeErr=mul(e,t);
 const lag=add(add(mul(2,power(edgeErr,2)),div(mul(add(grad,q(3923,1000)),add(W,q(29202,10000))),N)),div(mul(2,power(m,2),errorSq),N));
 const errorEnergy=div(sqrtup(mul(errorSq,lag)),N);
 fw=min(fw,power(add(sqrtup(q(614459361,1000000000)),sqrtup(errorEnergy)),2));
 const fz=mul(radius,absolute),mixed=mul(radius,high,fw);
 const Fm=min(oldFm,up(add(sqrtup(add(add(sig,power(fz,2)),mul(2,mixed))),mul(radius,add(mul(sqr,tv),gamma)))));
 const fop=mul(radius,power(vmax,2),sqrtup(mul(q(25588,1000),div(high,N))));
 const opBlock=(p,m)=>div(add(add(p,fop),sqrtup(add(power(sub(p,fop),2),mul(4,m)))),2);
 const Jodd=power(add(sqrtup(q(332142541,1000000000)),sqrtup(errorEnergy)),2),Jeven=power(add(sqrtup(q(286871994,1000000000)),sqrtup(errorEnergy)),2);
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
 const pf=[0,trace],bp=[q(1)],kfac=[1000000,0,508772,702590,416764,736848,959772,1403090,1362004,1330497,1307025,1285472,1269329,1253597,1244149,1234699,1223982,1218492,1209556,1203038,1200551,1196142,1195985,1193951,1190496,1187340,1184785,1185700,1184704,1185401,1184704,1182706,1185700,1185625,1190496,1193951,1195985,1196142,1200551,1203038,1209556,1214262,1222534,1234699,1244149,1250559,1266550,1285472,1307025,1330497,1362004,1401471,1453778,1524287,1599494,1679441,1738391,1738914,1739419,1703754,1000000],lim=60,ss=10n**30n;
 function fine(x){return q((x[0]*ss+x[1]-1n)/x[1],ss);}
 const tau=power(Fm,2),sigOdd=q(95,1000),xi=min(op,max(opEven,add(opBlock(sigOdd,mul(radius,high,Jodd)),mul(radius,add(mul(t,sigOdd),mul(add(t,power(t,2)),lam0))))));
 const head=q(498,1000),rest=max(0,sub(tau,power(head,2)));let opk=q(1),xik=q(1);for(let i=2;i<=lim;i++){pf[i]=fine(min(mul(tau,opk),add(mul(power(op,2),opk),mul(rest,xik))));opk=fine(mul(opk,op));xik=fine(mul(xik,xi));}
 let tail=q(0);const indiv=[];
 for(let k=1;k<=lim;k++){let h=q(0);for(let j=1;j<=k;j++)h=add(h,mul(pf[j],bp[k-j]));bp[k]=fine(div(h,k));
  const v=mul(q(kfac[k],1000000),bp[k]);if(k>r)tail=add(tail,v);else if(k>=5)indiv[k]=div(v,mul(radius,radius,low,q(1191,1000)));}
 for(let k=5;k<=r;k++)pieces[k]=min(pieces[k],indiv[k]);
 const alpha=mul(t,q(frac,100));
 const blockF=add(add(sqrtup(add(add(mul(power(alpha,2),sig),power(absolute,2)),mul(2,alpha,high,fw))),div(mul(add(1,div(1,alpha)),enclosure.square),N)),gamma);
 const changeF=frac===100?min(blockF,add(add(mul(sqrtup(sig),tv),gamma),absolute)):blockF,changeF2=power(changeF,2);
 const dEntry=add(mul(dv,q(1724,1000)),mul(power(M,2),dr)),rowD=power(add(mul(dv,sqrtup(q(1724,1000))),dark),2);
 const f3=mul(q(N,N-1),q(N,N-2)),f4=mul(f3,q(N,N-3));
 const realF2=min(mul(q(zcap,100),high),min(changeF2,power(add(add(mul(add(2,t),sqrtup(div(mul(r0,enclosure.square),N))),absolute),gamma),2)));
 const rem3=div(mul(f3,add(2,mul(q(2,3),dEntry)),realF2),N);
 const rem4=div(mul(q(3,2),f4,add(add(mul(6,r0),mul(4,sqrtup(mul(r0,rowD)))),rowD),realF2),N);
 const normBound=sqrtup(enclosure.square),quadratic=div(mul(q(704,100000),enclosure.square),low);
 const deriv=up(add(quadratic,div(add(q(640,1000),add(mul(q(216,1000),normBound),mul(q(475,1000),enclosure.square))),2)));
 const floor=le(q(12,1000),low)?q(1339,1000):le(q(5,1000),low)?q(1313,1000):le(q(2,1000),low)?q(1290,1000):q(0);
 const budget=down(sub(max(power(scale,2),floor),q(1,256)));
 let data=null;if(rawRadius===24){
  const scaleDiagonal=add(alpha,mul(add(1,div(1,alpha)),power(add(t,sqrtup(div(mul(lam0,enclosure.square),N))),2)));
  const fourierDiagonal=power(add(mul(M,sqrtup(sqrtup(mul(2,high)))),sqrtup(absolute)),2);
  const diagonal=add(add(scaleDiagonal,power(sub(vmax,vmin),2)),fourierDiagonal);
  const cMix=add(add(mul(alpha,sig),div(mul(add(1,div(1,alpha)),lam0,enclosure.square),N)),add(mul(lam0,gamma),mul(high,fw)));
  const two=colored(N,r,changeF,diagonal,sig,cMix,allColors?1:2);
  if(allColors)return two;
  for(let k=5;k<=r;k++)pieces[k]=min(pieces[k],div(two[k],mul(low,q(1191,1000))));
  if(frac===100){
   const absDiag=sqrtup(mul(60,rowD));
  const rawNash=add(mul(q(221,1000),high,power(ratio,2)),div(high,6*N*N));
  const rawCut=sqrtup(add(mul(q(5870,1000),rawNash),div(mul(q(161,1000),power(high,2)),4)));
  const baseScale=mul(sqrtup(lam0),add(mul(add(2,t),sqrtup(div(mul(r0,enclosure.square),N))),gamma));
  const fourChange=mul(sqrtup(lam0),add(mul(2,t),power(t,2)),sqrtup(div(mul(2,q(1643,100),high),N)));

   data={perturbOp:add(add(mul(power(vmax,2),sqrtup(div(mul(q(25588,1000),high),N))),mul(add(2,t),sqrtup(div(mul(r0,enclosure.square),N)))),gamma),absDiag,absMix:add(rawCut,add(baseScale,fourChange)),square:enclosure.square,vmin,vmax};
  }
 }
 return {pieces,data,realF2,earlyFactor:div(add(rem3,rem4),mul(realF2,low,q(1191,1000))),rt:div(tail,mul(radius,radius,low,q(1191,1000))),early:div(add(rem3,rem4),mul(low,q(1191,1000))),deriv,budget};
}

const degreeCaps=[1000000,0,508772,702590,416764,736848,959772,1403090,1362004,1330497,1307025,1285472,1269329,1253597,1244149,1234699,1223982,1218492,1209556,1203038,1200551,1196142,1195985,1193951,1190496,1187340,1184785,1185700,1184704,1185401,1184704,1182706,1185700,1185625,1190496,1193951,1195985,1196142,1200551,1203038,1209556,1214262,1222534,1234699,1244149,1250559,1266550,1285472,1307025,1330497,1362004,1401471,1453778,1524287,1599494,1679441,1738391,1738914,1739419,1703754,1000000];
function minimum(xs){return xs.reduce((a,b)=>le(a,b)?a:b);}
function prepare(a,b){
 const r=18,options=[[-101,100],[-110,100],[-125,100],[24,100],[30,100],[38,100],[50,100],[24,20],[24,45]];
 const vals=options.map(([p,f])=>onCircle(a,b,p,false,f)),v=vals.find(o=>o.data),pieces=Array(19).fill(q(0));
 for(let k=5;k<=r;k++)pieces[k]=minimum(vals.map(o=>o.pieces[k]));
 return {data:v.data,realF2:minimum(vals.map(o=>o.realF2)),earlyFactor:vals[0].earlyFactor,rt:minimum(vals.map(o=>o.rt)),pieces,deriv:v.deriv,budget:v.budget};
}
function error(pre,a,b,z){
 const {data,realF2,earlyFactor,rt,pieces}=pre,N=58,r=18;
 const upper=minimum([realF2,mul(q(z,100),b)]),F=sqrtup(upper);
 const alt=colored(N,r,F,data.absDiag,q(31138,100000),minimum([mul(sqrtup(q(31138,100000)),F),data.absMix]),2,power(data.absMix,2),minimum([F,data.perturbOp]));
 let loss=add(rt,mul(upper,earlyFactor));
 for(let k=5;k<=r;k++)loss=add(loss,minimum([pieces[k],div(alt[k],mul(a,q(1191,1000)))]));return loss;
}
function test(a,b,net,pre,z0,z1){
 const nl=error(pre,a,b,z1),quadratic=div(mul(q(704,100000),pre.data.square),a);
 const derivative=pre.deriv;
 const pair=mul(q(483,1000),q(z0,100));
 const adverse=add(derivative,max(nl,pair));
 const den=sub(1,mul(b,adverse));check(le(q(1,2),den),"log Taylor denominator");
 const drift=div(mul(b,power(adverse,2)),mul(2,den));
 const remaining=sub(sub(add(sub(sub(q(net,1000000),q(1,256)),quadratic),pair),nl),drift);
 return {remaining,nonlinear:nl,drift,pair};
}
function floorMicro(x){return Number(x[0]*1000000n/x[1]);}
function ceilMicro(x){return Number((x[0]*1000000n+x[1]-1n)/x[1]);}
const specs=[[700,850,986430,1002938,546],[850,1000,984700,1003443,734],[1000,1200,982480,1004124,1029],[1200,1400,980337,1004814,1373],[1400,1600,978256,1005514,1768],[1600,1800,976224,1006225,2215],[1800,1950,974728,1006766,2585],[1950,2050,973742,1007130,2849],[2050,2150,972765,1007497,3127],[2150,2250,971795,1007867,3419],[2250,2350,970832,1008239,3725],[2350,2450,969876,1008615,4045],[2450,2550,968926,1008994,4380]];
function plain(){
 let lo=40,stop=700,count=0,worst=q(10),left=0;const edges=[200,500,700];
 while(lo<stop){
  const hi=Math.min(Math.ceil(lo*1.09),...edges.filter(x=>x>lo));
  const a=q(lo,100000),b=q(hi,100000),pre=prepare(a,b);
  const adverse=add(pre.deriv,error(pre,a,b,200));
  check(le(pre.realF2,mul(2,b)),"unconditional Frobenius domain");
  const denominator=sub(1,mul(b,adverse));check(le(q(1,2),denominator),"log remainder");
  const gap=sub(sub(pre.budget,adverse),div(mul(b,power(adverse,2)),mul(2,denominator)));
  check(le(q(1,1000000),gap),"small interval "+lo+" "+decimal(gap));
  if(le(gap,worst)){worst=gap;left=lo;}lo=hi;count++;
 }
 return {interval:[".0004",".007"],cells:count,minimumSlackMillionths:floorMicro(worst),worstLeft:left+"/100000"};
}
function conditional(j,records,precomputed){
 const spec=specs[j],start=spec[0],stop=spec[1];
 const rows=precomputed||records.map(record=>require("./coupled-lag-fine").lowerPanel(record.order,...spec,record));
 if(rows.length!==3)throw Error("order count");
 for(const [i,row] of rows.entries())if(row.order!==i+58||row.low!==start||row.high!==stop||row.vmin!==spec[2]||row.vmax!==spec[3]||row.square!==spec[4]||row.unit!==1000000)throw Error("assignment bounds input");
 const highRows=records.map(r=>require("./correlated-raw-variance").lowerPanel(r.order,...spec,r));const caps=rows[0].caps,net=caps.map((v,k)=>Math.min(...rows.map(row=>{if(row.caps[k]!==v)throw Error("conditional bins");return row.net[k];})));
 const hnet=caps.map((c,j)=>Math.min(...highRows.map(h=>{if(h.caps[j]!==c)throw Error("upper variance bin");return h.net[j];})));if(caps[0]!==0||caps[caps.length-1]!==200)throw Error("conditional union");
 let lo=start,worst=q(10),where=null,cells=0;
 while(lo<stop){let hi=Math.min(lo+20,stop),local,idx;
  for(;;){const a=q(lo,100000),b=q(hi,100000),pre=prepare(a,b);
   check(spec[2]<=floorMicro(pre.data.vmin)&&ceilMicro(pre.data.vmax)<=spec[3]&&ceilMicro(pre.data.square)<=spec[4],"whole-shell scale enclosures");
   check(le(pre.realF2,mul(2,a)),"conditional Frobenius domain");
   const N=58,den=sub(sub(div(1,power(pre.data.vmax,2)),q(235,1000)),sqrtup(div(mul(q(25588,1000),b),N)));check(le(q(1,100),den),"capacity curvature");const ratio=cubert(div(b,N));const b2=add(mul(35,add(mul(q(221,1000),b,power(ratio,2)),div(b,6*N*N))),div(mul(50,power(b,2)),N)),loss=ceilMicro(div(b2,mul(den,a)));local=q(10);idx=0;
   for(let k=1;k<caps.length;k++){if(caps[k]<=caps[k-1])throw Error("bin order");
    if(le(pre.realF2,mul(a,q(caps[k-1],100)))&&k>1)break;
    const gap=test(a,b,Math.max(net[k],hnet[k]-loss),pre,caps[k-1],caps[k]).remaining;
    if(le(gap,local)){local=gap;idx=k;}
   }if(le(q(1,1000000),local)||hi-lo<=1)break;
   hi=lo+Math.ceil((hi-lo)/2);}
  check(le(q(1,1000000),local),"joint cell "+lo+" "+caps[idx]+" "+decimal(local));
  if(le(local,worst)){worst=local;where=[lo,hi,caps[idx-1],caps[idx]];}
  lo=hi;cells++;
 }return {interval:spec.slice(0,2),qUnit:100000,varianceUnit:100,varianceBins:caps.length-1,cells,minimumSlackMillionths:floorMicro(worst),worstCell:where};
}
function verify(records){return {orders:[58,60],plain:plain(),conditional:specs.map((_,j)=>conditional(j,records))};}
module.exports={verify,plain,conditional,degreeCaps,specs,prepare,q,ceilMicro,floorMicro,test};
