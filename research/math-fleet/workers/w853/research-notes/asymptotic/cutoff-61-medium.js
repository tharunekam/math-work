"use strict";
const fs = require("fs");
const {catalogue}=require("./reflected-excess-two");
const graph2=catalogue(14);const extra=require("./reflected-core-catalogue");const all2=extra.catalogue(14,2),graph3=extra.catalogue(14,3);
const {computeTail}=require("./angular-spectrum-tail-61");
const {refine}=require("./gram-even-resolvent");
const {bound:spectralTrial}=require("./signed-odd-temple-61");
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
const m=q(2544,1000),l=q(1083,1000),e=q(1100,1000),V0=q(3646,1000),lambda0=q(501,1000);
function cell(N,r,rawFloor,low,high,varianceLow,varianceHigh,rawGain){const rawF=min(sqrtup(div(mul(2,q(1643,100),high),N)),sqrtup(mul(varianceHigh,high)));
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
 const av=min(av0,div(sqrtup(mul(69,deltaSq)),low)),varV=min(div(power(width,2),4),div(deltaSq,N));
 const raw1=mul(m,add(q(2917,1000),e)),splus=add(mul(t,raw1),div(mul(maxRow,densitySq),2)),sminus=add(splus,div(power(m,2),2));
 const upp=mul(div(high,N),add(mul(4,add(mul(q(276,1000),splus),mul(q(115,1000),av))),mul(6,v2,power(vmax,2),densitySq)));
 const invFrobError=mul(div(high,N),add(mul(4,add(mul(q(276,1000),sminus),mul(q(115,1000),av))),div(mul(10,v2,densitySq),power(vmin,6))));
 const Xfro2=le(add(q(31134,100000),upp),mul(q(31134,100000),power(vmax,4)))?add(q(31134,100000),upp):mul(q(31134,100000),power(vmax,4));
 const tf=le(add(q(31134,100000),invFrobError),div(q(31134,100000),power(vmin,4)))?add(q(31134,100000),invFrobError):div(q(31134,100000),power(vmin,4));
 const sw=add(mul(2,splus),densitySq),spv=div(add(sw,mul(add(2,t),av)),2);
 const mass=min(power(vmax,2),add(1,div(mul(sw,high),N))),opx=min(mul(lambda0,power(vmax,2)),add(lambda0,div(mul(spv,high),N)));
 const dual=div(power(sub(q(31122,100000),div(mul(add(power(m,2),q(1643,100)),high),N)),2),tf);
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
 const naturalEnergy=q(590055710,1000000000);
 sumsW=min(sumsW,power(add(sqrtup(naturalEnergy),sqrtup(errorEnergy)),2));
 const mixed=up(mul(high,power(add(sqrtup(sumsW),sqrtup(mul(lambda0,varV,sumsA))),2)));
 const change=up(mul(rawF,power(vmax,2))),lam=up(add(sqrtup(add(add(Xfro2,power(change,2)),mul(2,mixed))),varV));
 const traceC=up(add(add(mass,varV),min(mul(V,sqrtup(mul(2,high))),mul(power(vmax,2),sqrtup(mul(63,varianceHigh,high))))));
 const D=up(max(1,sub(add(mul(q(1724,1000),power(vmax,2)),mul(power(M,2),dr)),1)));
 const naturalDiff=max(sub(1,power(vmin,2)),sub(power(vmax,2),1));
 const oldRowSquare=up(power(add(add(sqrtup(q(391,1000)),mul(naturalDiff,sqrtup(q(1724,1000)))),mul(power(M,2),sqrtup(mul(2,high)),sqrtup(q(1,N)))),2));
 const Sbase=q(1724,1000),Rbase=q(391,1000),Kedge=mul(Sbase,power(vmax,2));
 const naturalRow=add(add(add(Rbase,mul(2,sub(vmax,1),Rbase)),div(mul(2,vmax,Sbase,sub(Sbase,1),av,high),N)),mul(power(naturalDiff,2),add(1,Rbase)));
 const slope=max(1,sub(mul(2,Kedge),1)),cut=mul(4,M,edge,max(0,sub(Kedge,1)),q(656,1000),power(ratio,2));
 const rawRow=add(add(naturalRow,div(mul(2,M,grad,slope,high),N)),add(cut,div(mul(2,power(M,4),high),N)));
 const dualSet=[]; const chosen=dualSet.filter(c=>le(high,q(c.z,1000))&&le(q(c.l,100),vmin)&&le(vmax,q(c.h,100)));
 for(const rec of [{"z":20,"l":975,"h":1007,"u":[419,319,280,330,652,1518,3748],"g":[341,256,234,279,449,893,1983]},{"z":24,"l":971,"h":1008,"u":[424,326,294,376,767,1810,4487],"g":[345,263,247,309,517,1053,2364]},{"z":28,"l":968,"h":1010,"u":[430,335,310,423,883,2102,5227],"g":[351,272,262,340,586,1214,2745]},{"z":32,"l":964,"h":1011,"u":[435,342,326,469,998,2394,5967],"g":[356,279,276,370,655,1374,3126]},{"z":35,"l":961,"h":1012,"u":[439,348,338,504,1085,2613,6521],"g":[360,285,287,393,707,1495,3412]},{"z":40,"l":957,"h":1014,"u":[446,358,359,563,1231,2978,7446],"g":[367,295,305,431,793,1696,3888]},{"z":45,"l":953,"h":1016,"u":[453,369,380,622,1376,3343,8371],"g":[373,305,323,469,879,1896,4365]},{"z":50,"l":949,"h":1019,"u":[462,381,404,682,1522,3709,9296],"g":[382,316,343,509,966,2098,4842]},{"z":55,"l":944,"h":1021,"u":[470,393,426,741,1668,4074,10221],"g":[390,327,361,547,1053,2300,5318]},{"z":60,"l":940,"h":1023,"u":[477,404,449,800,1814,4440,11146],"g":[397,337,380,586,1139,2501,5795]}])if(le(high,q(rec.z,1000))&&le(q(rec.l,1000),vmin)&&le(vmax,q(rec.h,1000)))chosen.push(rec);
 const globalTiers=[{"z":20,"l":975,"h":1007,"s":98565,"g":[335422,240970,188776,159225,143483,137303,138793]},{"z":24,"l":971,"h":1008,"s":103030,"g":[339520,246045,195668,169081,157951,158957,171258]},{"z":28,"l":968,"h":1010,"s":106262,"g":[345049,252683,204518,182026,177900,190154,220546]},{"z":32,"l":964,"h":1011,"s":110414,"g":[349168,257849,212002,193796,197148,222058,273720]},{"z":35,"l":961,"h":1012,"s":113421,"g":[352852,262544,218475,203330,211813,245600,311665]},{"z":40,"l":957,"h":1014,"s":117287,"g":[359251,270939,231137,224408,248611,310356,426625]},{"z":45,"l":953,"h":1016,"s":120993,"g":[365608,279041,243472,245459,286622,380328,556202]},{"z":50,"l":949,"h":1019,"s":124555,"g":[374061,289806,258793,271841,335738,474290,737485]},{"z":55,"l":944,"h":1021,"s":128803,"g":[381184,299848,275919,302460,393326,584922,951558]},{"z":60,"l":940,"h":1023,"s":132050,"g":[387886,308995,291610,333012,456182,715879,1224355]}];const activeGlobal=globalTiers.filter(c=>le(high,q(c.z,1000))&&le(q(c.l,1000),vmin)&&le(vmax,q(c.h,1000)));for(const g of activeGlobal)chosen.push({u:Array(7).fill(1000000000),g:g.g.map(x=>Math.ceil(x/1000))});
 const cubeUpperBound=activeGlobal.reduce((u,a)=>min(u,q(a.s,1000000)),q(1,2));
 const rowSquare=up(chosen.reduce((v,c)=>min(v,q(c.u[0],1000)),min(oldRowSquare,rawRow)));
 const gF=rawF,gV=sqrtup(div(mul(q(391,1000),deltaSq),N));
 const v4err=mul(add(2,naturalDiff),add(2,t),gV);
 const Fsigned=up(add(sqrtup(add(add(Xfro2,power(change,2)),add(div(mul(2,q(333,100),high),N),mul(2,v4err,gF)))),varV));
 const finiteF=chosen.reduce((v,c)=>min(v,sqrtup(q(c.g[0],1000))),min(lam,Fsigned)); const h=max(finiteF,div(rowSquare,D));
 const cross=up(add(add(mul(V,power(M,2)),mul(2,power(M,3),tv)),add(mul(power(M,2),power(edge,2)),mul(M,add(tv,edge)))));
 const crossLow=down(sub(sub(mul(q(30985,100000),power(vmin,4)),mul(2,power(vmax,2),lambda0,varV)),div(mul(2,cross,high),N)));

 const x=opx,z=mul(min(rawF,mul(sqrtup(q(25587,1000)),rho)),power(vmax,2)),signedOp=mul(min(rawF,mul(sqrtup(q(25550,1000)),rho)),power(vmax,2));
 const topOdd=min(mul(lambda0,power(vmax,2)),add(lambda0,div(mul(1,spv,high),N)));
 const topEven=min(mul(q(235,1000),power(vmax,2)),add(q(235,1000),div(mul(spv,high),N)));
 const mixOdd=up(mul(high,power(add(sqrtup(q(314467880,1000000000)),sqrtup(errorEnergy)),2)));
 const mixEven=up(mul(high,power(add(add(sqrtup(q(279681321,1000000000)),sqrtup(errorEnergy)),sqrtup(mul(q(235,1000),varV,sumsA))),2)));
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
  const regular=q([0,0,0,46160,38459,32697,28251,24740,21919,19619,17722,16140,14807,13674,12705,11869,11143,10522,10116,9757,9448,9184,8946,8728,8528][j],100000),curvature=q([0,0,0,30518,61036,138921,403255,1175285,3435285,10057884,29473595,86408155,253381142,743092135,2179391721,6392047080,18747812529,54987528281,161279534611,473036934911,1387430389391,4069373309513,11935591605718,35007444769295,102677880675161][j],100);
  const Rneg=max(0,sub(Kedge,1)),Cp=max(1,mul(power(Rneg,j-2),sub(mul(j,Kedge),1)));
  const lin=add(div(mul(j,M,grad,Cp,high),N),mul(2,j,M,edge,power(Rneg,j-1),q(656,1000),power(ratio,2)));
  a=min(a,add(add(regular,lin),div(mul(curvature,high),N)));
 }for(const c of chosen)for(let k=2;k<=Math.min(8,j);k++)a=min(a,mul(q(c.u[k-2],1000),power(peak,j-k)));
 const long=mul(rowSquare,power(supLong,j-2)),loop=mul(power(div(power(h,2),eta),2),power(supLong,j-2));
   moments[j]=up(sqrtup(max(a,long,loop)));
 }
 const tpMoment=q(0);
 const c=[q(1)],p=[q(1)],infl=[q(1)],blocks=[q(0)];let adverse=q(0),factor=q(1),nf=q(1);const deficit=[[q(1),q(0),q(0),q(0),q(0),q(0),q(0)]],abs2=[q(0)],marked3=[q(0)],marked2=[q(0)],abs1=[q(0)],edgeCaps=new Map(),marks=[q(0)],pairs=[q(1)],oldBlocks=[q(0)],invN=q(1,N);
 const inv=up(sqrtup(q(1,N)));
 for(let k=1;k<=r;k++){
   let a=q(0);for(let j=2;j<=k;j++)a=add(a,mul(moments[j],power(inv,j-2),c[k-j]));
   c[k]=div(a,k);p[k]=k%2?q(0):div(mul(eta,p[k-2]),k);
   deficit[k]=[q(0),q(0),q(0),q(0),q(0),q(0),q(0)];for(let t=0;t<=6;t++){let v=q(0);for(let l=2;l<=Math.min(k,t+2);l++)v=add(v,mul(moments[l],power(inv,l-2),deficit[k-l][t-l+2]));deficit[k][t]=div(v,k);}
   factor=mul(factor,k);nf=mul(nf,q(N,N-k+1));oldBlocks[k]=mul(factor,sub(power(c[k],2),power(p[k],2)));
   blocks[k]=sub(oldBlocks[k],mul(factor,add(mul(2,p[k],deficit[k][2]),power(deficit[k][1],2))));
   const ex2=mul(factor,add(add(mul(2,p[k],deficit[k][4]),mul(2,deficit[k][1],deficit[k][3])),power(deficit[k][2],2)));
   blocks[k]=sub(blocks[k],ex2);let ex3=q(0);for(let i=0;i<=6;i++)ex3=add(ex3,mul(factor,deficit[k][i],deficit[k][6-i]));blocks[k]=sub(blocks[k],ex3);
   let mark=q(0);const f2=power(finiteF,2),positive=k%2===0;
   function trU(k){return min(mul(f2,power(eta,k-2)),add(power(eta,k),mul(restSquare,power(xiSound,k-2))));}
 function trL(k){return power(eig.low,k);}
 const rowMin=power(max(0,sub(q(4,10),add(mul(naturalDiff,sqrtup(q(1391,1000))),mul(power(M,2),sqrtup(div(mul(2,high),N)))))),2);
 function dv(k){const mx=mul(rowSquare,power(eta,k-2)),mn=k===2?rowMin:q(0),tr=max(trL(k),min(trU(k),div(add(mx,mn),2)));return max(0,mul(sub(mx,tr),sub(tr,mn)));}
 function f8(a,b){return min(mul(rowSquare,f2,power(eta,a+b-4)),add(mul(trU(a),trU(b)),sqrtup(mul(dv(a),dv(b)))));}
 function dumb(a,b,v){return mul(sqrtup(mul(dv(a),dv(b))),power(evenCap,v));}
    for(let a=2;a<=k;a+=2){for(let b=2;a+b<=k;b+=2){
    if(a+b===k&&a<=b)mark=add(mark,mul(q(3,a===b?2:1),f8(a,b),invN));
    const v=k-a-b;if(v>=1)mark=add(mark,mul(q(1,4),dumb(a,b,v),invN));
   }}
   for(let a=1;a<=k;a++){for(let b=1;a+b<k;b++){const d=k-a-b;if(a%2!==b%2||a%2!==d%2)continue;
    const trF=z=>sqrtup(min(mul(f2,power(eta,2*z-2)),add(power(eta,2*z),mul(restSquare,power(xiSound,2*z-2)))));let th=k===3?min(cubeUpperBound,mul(min(q(1,2),f2),sub(1,min(q(1,2),f2)))):mul(rowSquare,f2,power(eta,k-4));for(const [l,j,t] of [[a,b,d],[b,d,a],[d,a,b]])if(l>=2)th=min(th,mul(rowSquare,power(eta,l-2),trF(j),trF(t)));for(const [l,j,t]of [[a,b,d],[b,d,a],[d,a,b]]){const peakA=l===1?peak:mul(rowSquare,power(eta,l-2)),peakB=j===1?peak:mul(rowSquare,power(eta,j-2));
 let mix=min(mul(power(peakA,2),power(trF(j),2)),mul(power(peakB,2),power(trF(l),2)));
 if(j===1&&l===1)mix=chosen.reduce((u,v)=>min(u,q(v.g[2],1000)),mix);
 const inner=l+j===2?max(tpMoment, power(eig.low,2)):power(eig.low,l+j);
 const diff=max(0,sub(mix,power(inner,2)));
 th=min(th,mul(sqrtup(diff),trF(t)));
 }mark=add(mark,mul(q(2,3),th,invN));}}
   marks[k]=mark;
   abs1[k]=k===3?mul(q(2,3),invN,chosen.reduce((u,v)=>min(u,q(v.g[1],1000)),mul(peak,f2))):mark;
   function pRoot(x,p){const t=1000000000n,K=BigInt(p);let l=0n,h=t;while(h**K*x[1]<x[0]*t**K)h*=2n;while(h-l>1n){const m=(h+l)/2n;if(m**K*x[1]<x[0]*t**K)l=m;else h=m;}return q(h,t);}
   function cap(loop,l,p){const key=[loop,l,p].join(",");if(edgeCaps.has(key))return edgeCaps.get(key);
    const tail=mul(rowSquare,power(eta,l>=2?l-2:0)),tr=z=>min(mul(f2,power(eta,z-2)),add(power(eta,z),mul(restSquare,power(xiSound,z-2))));
    let mom;
    if(loop){mom=mul(tr(l),power(tail,p-1));}
    else if(l===1){mom=chosen.reduce((u,v)=>min(u,q(v.g[p-2],1000)),mul(f2,power(peak,p-2)));}
    else{mom=mul(tr(2*l),power(tail,p-2));}
    const z=pRoot(mom,p);edgeCaps.set(key,z);return z;
   }
   let twice=q(0);for(const rec of graph2.signatures[k]){let v=q(rec.weight,graph2.unit);for(const [b,l,p]of rec.edges)v=mul(v,cap(b,l,p));twice=add(twice,v);}
   function graphs(table,part){let val=q(0);for(const rec of table[part][k]){let v=q(rec.weight,table.unit);for(const [b,l,p] of rec.edges)v=mul(v,cap(b,l,p));val=add(val,v);}return val;}
   abs2[k]=div(add(twice,graphs(all2,"positive")),N*N);
   marked3[k]=div(add(graphs(graph3,"signatures"),graphs(graph3,"positive")),N**3);
   for(let i=3;i<=k;i++){marked3[k]=add(marked3[k],mul(abs1[i],abs2[k-i]));for(let j=3;i+j+3<=k;j++)marked3[k]=add(marked3[k],div(mul(abs1[i],abs1[j],abs1[k-i-j]),6));}
   marked2[k]=div(twice,N*N);for(let j=3;2*j<k;j++)marked2[k]=add(marked2[k],mul(abs1[j],abs1[k-j]));
   if(k%2===0){const h=k/2;let w=q(0);for(let j=1;j<=h;j++){const tr=min(mul(f2,power(eta,2*j-2)),add(power(eta,2*j),mul(restSquare,power(xiSound,2*j-2))));w=add(w,mul(tr,pairs[h-j]));}pairs[h]=div(w,k);}
   if(k%2===0){const j=k/2;let coeff=q(0);for(let l=1;l<=j;l++){const orig=mul(sub(power(h,2),power(eta,2)),power(eta,2*l-2));const better=mul(restSquare,power(xiSound,2*l-2));coeff=add(coeff,mul(min(orig,better),infl[j-l]));}infl[j]=div(coeff,2*j);}
   let ec=q(0);for(let j=0;2*j<=k;j++)ec=add(ec,mul(infl[j],blocks[k-2*j]));
   for(let j=0;2*j<=k;j++)ec=add(ec,mul(pairs[j],add(marks[k-2*j],add(marked2[k-2*j],marked3[k-2*j]))));
   let orig=q(0);for(let j=0;2*j<=k;j++)orig=add(orig,mul(infl[j],oldBlocks[k-2*j]));ec=min(ec,orig);
   if(k===3){const vv=min(q(1,2),power(finiteF,2));ec=min(ec,div(mul(q(2,3),min(cubeUpperBound,mul(vv,sub(1,vv)))),N));}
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
 const bCross=add(q(31122,100000),mul(-1,add(add(mul(2,add(div(mul(q(31134,100000),sminus,high),N),mul(q(8,100),sqrtup(div(deltaSq,N))))),mul(lambda0,varV)),add(div(mul(q(178,10),high),N),mul(add(2,t),gV,gF)))));
 const tpLower=le(0,bCross)?div(power(bCross,2),q(31134,100000)):q(0);
 const Qraw=q(50,100),prefixRaw=add(mul(q(221,1000),high,power(ratio,2)),div(high,6*N*N)),rowVariation=add(div(sqrtup(add(mul(125,prefixRaw),div(mul(121,power(high,2)),4))),N),div(mul(2,power(m,2),sqrtup(div(q(1643,100),N)),high),N));
 const Hnorm=div(sqrtup(mul(Qraw,add(Qraw,sub(mul(2,maxRow),1)))),N);
 const trueSecond=down(sub(q(31122,100000),add(div(mul(q(339,100),high),N),add(mul(4,add(div(mul(q(31134,100000),sminus,high),N),add(mul(q(8,100),sqrtup(div(deltaSq,N))),mul(sqrtup(deltaSq),rowVariation)))),mul(2,Hnorm,deltaSq)))));
 const sigmaInput=[null,[3112596492086,3113322419649,726949530987,-5817534974082,10000033922752,961211223026],null,[653100547592,653331772764,265260279022,-685589303012,1894526941493,125288224868],null,[157991202856,158076405223,70562313441,-151883718422,468767036424,30071018958],null,[39250681894,39280285365,17874726839,-37057053604,117082030886,7471117037],null,[9805396648,9815230910,4484426756,-9233794726,29285977946,1867689984],null,[2452304092,2455481701,1122862557,-2312006258,7327766642,467561605],null,[613442940,614454243,281054540,-579793364,1833686047,117113090]];function powerSupport(t){const a=sigmaInput[2*t-1].map(v=>q(v,10000000000000));const lowering=add(mul(2,add(div(mul(a[1],sminus,high),N),mul(a[2],sqrtup(div(deltaSq,N))))),add(mul(a[5],high,sqrtup(deltaSq)),div(mul(a[4],maxRow,deltaSq),N)));const raw=div(mul(a[3],le(a[3],0)?high:low),2);return down(add(a[0],mul(2*t,sub(raw,lowering))));}
 const dd=[q(1)];let lead=q(1);const maximumOrder=63;let lowerFalling=q(1);
 for(let j=1;2*j<=r;j++){
   let acc=mul(max(trueSecond,add(powerSupport(1),power(max(0,sub(mul(power(vmin,2),sub(sqrtup(mul(varianceLow,low)),q(1,1000000000))),mul(add(2,t),sqrtup(div(mul(q(1391,1000),deltaSq),N))))),2)),dual,tpLower,crossLow,power(sp,2),mul(power(vmin,4),sub(q(31122,100000),div(mul(q(4811,100),high),N)))),dd[j-1]);
   for(let t=2;t<=j;t++){
     const base=mul(q(6529,100000),power(q(6529,31134),t-2));
     const loss=div(mul(2*t,q(212,10),power(lambda0,2*t-3),high),N);
     const low=mul(power(vmin,4*t),sub(base,loss));
     acc=add(acc,mul(max(power(sp,2*t),low,powerSupport(t)),dd[j-t]));
   }
   dd[j]=div(acc,2*j);lowerFalling=mul(lowerFalling,q(maximumOrder*maximumOrder,(maximumOrder-2*j+1)*(maximumOrder-2*j+2)));
   lead=add(lead,mul(lowerFalling,dd[j]));
 }
 const normalized=down(sub(sub(lead,adverse),tail));
 check(le(0,normalized),"positive stochastic permanent");
 const oldGain=le(q(48,1000),low)?q(1406,1000):le(q(40,1000),low)?q(1393,1000):le(q(32,1000),low)?q(1383,1000):le(q(22,1000),low)?q(1374,1000):le(q(20,1000),low)?q(1368,1000):le(q(18,1000),low)?q(1360,1000):le(q(16,1000),low)?q(1355,1000):q(1339,1000);
 const b2=add(mul(34,add(mul(q(221,1000),high,power(ratio,2)),div(high,6*N*N))),div(mul(50,power(high,2)),N)),kappa=sub(sub(div(1,power(vmax,2)),q(235,1000)),min(rawF,mul(sqrtup(q(25587,1000)),rho)));check(le(q(1,100),kappa),"capacity quadratic");const gain=max(oldGain,sub(rawGain,div(b2,mul(kappa,low))));const endpoint=down(mul(normalized,explow(mul(low,sub(gain,q(1,256))),5)));
 return {gain,lead,restSquare,eig,evenCap,xiSound,rowSquare,f2:power(finiteF,2),trueSecond,tpLower,dd,endpoint,normalized,adverse:up(adverse),tail,scaleLow,lam,traceC,eta,peak,deltaAmp,vmin,vmax};
}




const schedules=[[2000,2500,2200,2400],[2400,2900,2400,2900],[2900,3500,2900,3500],[3500,4200,3500,4200],[4200,4800,4200,4800],[4800,5400,4800,5400]];
function shell(j,rows){
 const [ql,qh,start,stop]=schedules[j],goal=q(119285,100000);if(!rows)rows=[61,62,63].map(n=>require("./raw-variance-assignment").pricesForVariance(n,ql,qh));
 const br=rows[0].breaks;check(br[0]===0&&rows.length===3&&rows.every((r,i)=>r.n===i+61&&r.qlo===ql&&r.qhi===qh&&r.unit===1000000&&r.breaks.join(',')===br.join(',')),"energy dual inputs");
 const top=Math.max(...rows.map(r=>r.maxVariance)),nn=br.map((_,i)=>Math.min(...rows.map(r=>r.raw[i])));check(top<=br[br.length-1]*10000,"all raw variance attained");
 let at=start,least=q(3),where=[],count=0;
 while(at<stop){let hi=Math.min(stop,at+(at<2360?15:70)),w=q(4),bin=0;
  for(;;){w=q(4);for(let i=1;i<br.length&&br[i-1]*10000<top;i++){
   let best=q(0);for(const degree of [12,13,14,10]){const c=cell(61,degree,q(64573663,1000000000),q(at,100000),q(hi,100000),q(br[i-1],100),q(br[i],100),q(nn[i],1000000));best=max(best,c.endpoint);if(le(goal,best))break;}
   if(le(best,w)){w=best;bin=i;}if(!le(goal,best))break;
  }if(le(goal,w)||hi<=at+1)break;hi=at+Math.ceil((hi-at)/2);}
  check(le(goal,w),"joint direct cell "+at+" to "+hi+" variance "+br[bin-1]+".."+br[bin]+" value "+decimal(w));if(le(w,least)){least=w;where=[at,hi,br[bin-1],br[bin]];}at=hi;count++;
 }
 return {interval:[start,stop],unit:100000,varianceUnit:100,cells:count,min:decimal(least),worstCell:where,rows};
}
function verify(prices,globalTiers,table){
 const hh=[{"z":20,"l":975,"h":1007,"u":[419,319,280,330,652,1518,3748],"g":[341,256,234,279,449,893,1983]},{"z":24,"l":971,"h":1008,"u":[424,326,294,376,767,1810,4487],"g":[345,263,247,309,517,1053,2364]},{"z":28,"l":968,"h":1010,"u":[430,335,310,423,883,2102,5227],"g":[351,272,262,340,586,1214,2745]},{"z":32,"l":964,"h":1011,"u":[435,342,326,469,998,2394,5967],"g":[356,279,276,370,655,1374,3126]},{"z":35,"l":961,"h":1012,"u":[439,348,338,504,1085,2613,6521],"g":[360,285,287,393,707,1495,3412]},{"z":40,"l":957,"h":1014,"u":[446,358,359,563,1231,2978,7446],"g":[367,295,305,431,793,1696,3888]},{"z":45,"l":953,"h":1016,"u":[453,369,380,622,1376,3343,8371],"g":[373,305,323,469,879,1896,4365]},{"z":50,"l":949,"h":1019,"u":[462,381,404,682,1522,3709,9296],"g":[382,316,343,509,966,2098,4842]},{"z":55,"l":944,"h":1021,"u":[470,393,426,741,1668,4074,10221],"g":[390,327,361,547,1053,2300,5318]},{"z":60,"l":940,"h":1023,"u":[477,404,449,800,1814,4440,11146],"g":[397,337,380,586,1139,2501,5795]}],gg=[{"z":20,"l":975,"h":1007,"s":98565,"g":[335422,240970,188776,159225,143483,137303,138793]},{"z":24,"l":971,"h":1008,"s":103030,"g":[339520,246045,195668,169081,157951,158957,171258]},{"z":28,"l":968,"h":1010,"s":106262,"g":[345049,252683,204518,182026,177900,190154,220546]},{"z":32,"l":964,"h":1011,"s":110414,"g":[349168,257849,212002,193796,197148,222058,273720]},{"z":35,"l":961,"h":1012,"s":113421,"g":[352852,262544,218475,203330,211813,245600,311665]},{"z":40,"l":957,"h":1014,"s":117287,"g":[359251,270939,231137,224408,248611,310356,426625]},{"z":45,"l":953,"h":1016,"s":120993,"g":[365608,279041,243472,245459,286622,380328,556202]},{"z":50,"l":949,"h":1019,"s":124555,"g":[374061,289806,258793,271841,335738,474290,737485]},{"z":55,"l":944,"h":1021,"s":128803,"g":[381184,299848,275919,302460,393326,584922,951558]},{"z":60,"l":940,"h":1023,"s":132050,"g":[387886,308995,291610,333012,456182,715879,1224355]}],ref={"first":61,"last":69,"scaleBounds":[".93","1.05"],"displacementUpper":".16","binCount":64,"tableUnit":"100000","curvatureUnit":"100","regular":[0,0,0,46160,38459,32697,28251,24740,21919,19619,17722,16140,14807,13674,12705,11869,11143,10522,10116,9757,9448,9184,8946,8728,8528],"curvature":[0,0,0,30518,61036,138921,403255,1175285,3435285,10057884,29473595,86408155,253381142,743092135,2179391721,6392047080,18747812529,54987528281,161279534611,473036934911,1387430389391,4069373309513,11935591605718,35007444769295,102677880675161]};
 function same(t,x){return t.z===x.z&&t.scales[0]===x.l&&t.scales[1]===x.h;}
 for(const t of hh){const r=prices.find(v=>same(v,t));check(r&&r.order[0]<=61&&r.order[1]>=63,"order-specific assignment");const rows=r.rows.filter(v=>v.order>=61&&v.order<=63);check(rows.length===3&&rows.every((v,i)=>v.order===i+61),"row moment coverage");for(const v of rows)for(let j=0;j<7;j++)check(v.upper[j]<=t.u[j]&&v.globalUpper[j]<=t.g[j],"scaled moment");}
 for(const t of gg){const r=globalTiers.find(v=>same(v,t));check(r&&r.first<=61&&r.last>=63&&r.unit===1000000,"global assignment");const rows=r.rows.filter(v=>v.order>=61&&v.order<=63);check(rows.length===3&&rows.every((v,i)=>v.order===i+61),"global moment coverage");for(const v of rows){check(v.signedThird<=t.s,"signed third");for(let j=0;j<7;j++)check(v.absolute[j]<=t.g[j],"absolute moment");}}
 check(table.first===ref.first&&table.last===ref.last&&table.tableUnit===ref.tableUnit&&table.curvatureUnit===ref.curvatureUnit,"transport input");for(let j=3;j<=24;j++)check(table.regular[j]<=ref.regular[j]&&table.curvature[j]<=ref.curvature[j],"transport moment");

 const moments=require("./natural-schatten-tangents").verify(61,66),refp=[null,[3112596492086,3113322419649,726949530987,-5817534974082,10000033922752,961211223026],null,[653100547592,653331772764,265260279022,-685589303012,1894526941493,125288224868],null,[157991202856,158076405223,70562313441,-151883718422,468767036424,30071018958],null,[39250681894,39280285365,17874726839,-37057053604,117082030886,7471117037],null,[9805396648,9815230910,4484426756,-9233794726,29285977946,1867689984],null,[2452304092,2455481701,1122862557,-2312006258,7327766642,467561605],null,[613442940,614454243,281054540,-579793364,1833686047,117113090]];check(moments.unit===10000000000000,"natural power unit");
 for(const p of [1,3,5,7,9,11,13])for(let j=0;j<6;j++)check(j===0||j===3?moments.powers[p][j]>=refp[p][j]:moments.powers[p][j]<=refp[p][j],"natural supporting moments");
 return {orders:[61,63],interval:[".022",".054"],shelves:schedules.map((v,j)=>shell(j)),naturalPowerBounds:moments};}
module.exports={verify,shell};