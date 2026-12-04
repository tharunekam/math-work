"use strict";
// All coefficients are ascending. Run with Node.js or any BigInt-capable JS engine.
function igcd(a,b) { a=a<0n?-a:a; b=b<0n?-b:b; while(b){const t=a%b;a=b;b=t}return a}
function rat(a,b=1n) { a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=igcd(a,b);return [a/g,b/g] }
const add=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>rat(x[0]*y[0],x[1]*y[1]),div=(x,y)=>rat(x[0]*y[1],x[1]*y[0]);
const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],txt=x=>String(x[0])+(x[1]===1n?"":"/"+x[1]),sq=x=>mul(x,x),qmul=(x,s)=>mul(x,rat(s)),zero=rat(0),one=rat(1);
function check(b,why){if(!b)throw Error(why)}
function polyMul(P,Q){const C=Array.from({length:P.length+Q.length-1},()=>zero);for(let i=0;i<P.length;i++)for(let j=0;j<Q.length;j++)C[i+j]=add(C[i+j],mul(P[i],Q[j]));return C}
function polyVal(P,x){let y=zero;for(let i=P.length-1;i>=0;i--)y=add(P[i],mul(y,x));return y}
function rqgcd(a,b){return rat(igcd(a[0]*b[1],b[0]*a[1]),a[1]*b[1])}
function sroot(x){if(x<0n)return null;if(x<=1n)return x;let r=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let s=(r+x/r)/2n;if(s>=r)break;r=s}return r*r===x?r:null}
function rss(x){const a=sroot(x[0]),b=sroot(x[1]);return a===null||b===null?null:rat(a,b)}
function run(){
const xs=[rat(11),rat(1,2),rat(13,68),rat(7,2),rat(29,4),rat(16,17)],ys=[rat(450),rat(9),rat(-135,34),rat(90),rat(495,2),rat(-297,17)];
const slopes=[1,4,34], C=slopes.reduce((p,a)=>p*a,1), G=xs.reduce((p,x)=>polyMul(p,[neg(x),one]),[one]), F=slopes.reduce((p,a)=>polyMul(p,[one,rat(a)]),[one]);
const L1=[rat(-12),rat(42)],L2=[rat(-57),rat(42)],lp=polyMul(L1,L2),R=F.map((fi,i)=>div(sub(fi,lp[i]||zero),rat(C)));
const D=sub(sq(R[0]),G[0]),RR=polyMul(R,R);
check(eq(D,rat(2025,18496)),"wrong D");
for(let i=0;i<RR.length;i++) check(eq(sub(RR[i],G[i]),mul(D,F[i]||zero)),"residual coefficient");
const e1=neg(G[5]),e2=G[4],e3=neg(G[3]),e4=G[2],e5=neg(G[1]),[V,b,u]=R;
check(eq(u,div(neg(e1),rat(2)))&&eq(b,div(sub(qmul(e2,4),sq(e1)),rat(8))),"interpolation");
const coeff=[add(qmul(mul(b,V),2),e5),sub(add(qmul(mul(u,V),2),sq(b)),e4),add(add(qmul(V,2),e3),qmul(mul(u,b),2))];
for(let i=0;i<3;i++)check(eq(div(coeff[i],D),F[i+1]),"normalized coefficient");
const branches={};for(const a of slopes){let A=rat(a),a2=sq(A),a3=mul(a2,A),w=rss(xs.reduce((z,x)=>mul(z,add(one,mul(A,x))),one));check(w!==null,"nonsquare product");let base=add(sub(div(one,a3),div(u,a2)),div(b,A));let v0=div(w,a3);let sign=eq(V,add(base,v0))?"+":eq(V,sub(base,v0))?"-":"";check(sign!=="","slope branch");branches[a]={productSquareRoot:txt(w),branch:sign}}
for(let i=0;i<6;i++){check(eq(polyVal(F,xs[i]),sq(ys[i])),"ordinate");check(eq(polyVal(i<3?L1:L2,xs[i]),ys[i]),"secant");check(eq(sq(polyVal(R,xs[i])),mul(D,sq(ys[i]))),"marked ordinate")}
const roots=slopes.map(a=>rat(-1,a)),charts=[];for(let pole of [null,...roots]){let X,Y;if(pole===null){X=xs;Y=roots}else{const z=x=>div(one,sub(x,pole));X=xs.map(z);Y=[zero,...roots.filter(r=>!eq(r,pole)).map(z)]}const cmp=(a,b)=>Number(sub(a,b)[0]>0n)-Number(sub(a,b)[0]<0n);let xx=[...X].sort(cmp),yy=[...Y].sort(cmp);let gap=X.slice(1).reduce((a,b)=>rqgcd(a,sub(b,X[0])),zero),span=sub(yy[2],yy[0]);let outside=cmp(xx[0],yy[2])>0||cmp(xx[xx.length-1],yy[0])<0;let blocked=!outside||cmp(gap,span)<=0;check(blocked,"unresolved chart");charts.push({pole:pole===null?"infinity":txt(pole),allMarksOutsideRootRange:outside,markDifferenceGcd:txt(gap),finiteRootSpan:txt(span),blocked})}
return {coefficients:slopes,marks:xs.map(txt),signedOrdinates:ys.map(txt),F:F.map(txt),R:R.map(txt),D:txt(D),squareRootD:txt(rss(D)),slopeBranches:branches,normalizationCharts:charts,originalIntegerWitnessCount:xs.filter(x=>x[1]===1n).length}
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
