'use strict';
const {Q,add,sub,mul,div,scale,sq,logBounds,enclose}=require('./sub-square-root-pair-kernel').rational;
const zero=Q(0),one=Q(1),half=Q(1,2);
function check(x){if(!x)throw Error('rational endpoint');}
function interval(q){return [q,q];}
function plus(a,b){return a.map((q,i)=>add(q,b[i]));}
function times(c,a){return c[0]<0n?[mul(c,a[1]),mul(c,a[0])]:a.map(q=>mul(c,q));}
function integral(s,t,constant,linear,inverse){
 const width=sub(t,s),area=scale(sub(sq(t),sq(s)),1,2);
 return plus(interval(add(mul(constant,width),mul(linear,area))),times(inverse,logBounds(div(t,s))));
}
function wedge(s,t,A,B){
 // Integrate v from s to t and u from A+Bv to 1/2, with density 1/v.
 const b=half;
 return {
  probability:integral(s,t,sub(zero,B),zero,sub(b,A)),
  gain:integral(s,t,sub(add(sub(b,A),B),scale(mul(A,B),2)),sub(sub(zero,B),sq(B)),sub(add(sub(sq(b),b),A),sq(A))),
  restart:integral(s,t,sub(zero,mul(A,B)),scale(sq(B),-1,2),scale(sub(sq(b),sq(A)),1,2))
 };
}
function upperPair(s,t){
 return {gain:integral(s,t,Q(-3,2),Q(2),Q(1,4)),restart:integral(s,t,zero,half,Q(-1,8))};
}
// Gafni–Tao, arXiv:2505.24017, (1.9), Theorem 1.3 and Tables 1 and 2.
// 1/2 <= sigma < 1. After 7/10 these decreasing branches have only downward jumps.
// The decreasing upper envelope is held constant past 14/15 up to 23/24.
const grid=12000, bigGrid=BigInt(grid), million=1000000n;
function densityBound(i){
 const s=grid;
 let n,d;
 if(10*i<=7*s){n=3*s;d=2*s-i;}
 else if(25*i<=19*s){n=15*s;d=3*s+5*i;}
 else if(167*i<=127*s){n=9*s;d=8*i-2*s;}
 else if(17*i<=13*s){n=15*s;d=13*i-3*s;}
 else if(22*i<=17*s){n=6*s;d=5*i-s;}
 else if(53*i<=41*s){n=2*s;d=9*i-6*s;}
 else if(9*i<=7*s){n=9*s;d=7*i-s;}
 else if(2347*i<=1867*s){n=9*s;d=8*(2*i-s);}
 else if(8*i<=7*s){n=3*s;d=2*i;}
 else if(314*i<=279*s){n=3*s;d=10*i-7*s;}
 else if(10*i<=9*s){n=24*s;d=30*i-11*s;}
 else if(34*i<=31*s){n=3*s;d=10*i-7*s;}
 else if(15*i<=14*s){n=11*s;d=48*i-36*s;}
 else if(24*i<23*s){n=55;d=44;} // 11/(48*(14/15)-36)=5/4
 else {n=1;d=1;}
 return [BigInt(n),BigInt(d)];
}
function ceilDivide(n,d){return (n+d-1n)/d;}
function exceptionalBound(thousandths){
 const t=BigInt(thousandths),h=1000n-t;
 let upper=h*1000n; // contribution 1-theta, equation (1.9)
 for(let i=grid/2;i<grid;i++){
  const left=BigInt(i),right=left+1n;
  const [a,b]=densityBound(i<7*grid/10?i+1:i);
  // Include a whole cell unless it fails the density threshold with slack.
  if(a*h*million<(million-1n)*1000n*b)continue;
  const den=1000n*bigGrid*b;
  let u=ceilDivide(million*(h*(bigGrid-left)*a+(2n*right-bigGrid)*1000n*b),den);
  if(i>=3*grid/4){
   const f=4n*left-bigGrid;
   const g=ceilDivide(million*(h*(bigGrid-left)*12n*bigGrid+(4n*right-3n*bigGrid)*1000n*f),1000n*bigGrid*f);
   if(g<u)u=g;
  }
  if(u>upper)upper=u;
 }
 return Q(upper,million);
}
function cmp(a,b){const n=a[0]*b[1]-b[0]*a[1];return n<0n?-1:n>0n?1:0;}
function roundRange(pair){
 const unit=10n**18n;
 return pair.map(([n,d],i)=>{
  const q=n*unit/d,r=n*unit%d;
  return Q(q+(i===0&&r<0n?-1n:i===1&&r>0n?1n:0n),unit);
 });
}
function run(){
 const a=Q(30,43),k=Q(40,59),c=Q(15,28),j=Q(20,39),gamma=Q(9,100);
 const pair=upperPair(c,a),jia=upperPair(j,c);
 let G=plus(interval(mul(a,sub(one,a))),plus(pair.gain,times(Q(1,200),jia.gain)));
 let R=plus(interval(scale(sub(one,sq(a)),1,2)),plus(pair.restart,times(Q(1,200),jia.restart)));
 let mass=interval(zero);
 const records=[];
 function addWedge(s,t,intercept,slope){
  if(cmp(s,t)>=0)return;
  const w=wedge(s,t,intercept,slope);
  G=plus(G,roundRange(w.gain));R=plus(R,roundRange(w.restart));mass=plus(mass,roundRange(w.probability));
 }
 for(let z=140;z<=440;z+=20){
  const s=Q(1000,2000-z),t=z===440?a:Q(1000,2000-z-20);
  const mu=exceptionalBound(z),B=scale(sub(mu,one),1,2);
  check(cmp(mu,half)>0&&cmp(mu,one)<0);
  const cross=div(half,sub(a,B));
  const min=(x,y)=>cmp(x,y)<0?x:y,max=(x,y)=>cmp(x,y)>0?x:y;
  addWedge(s,min(cross,t),half,B);
  addWedge(max(s,cross),t,zero,a);
  records.push([z,mu[0].toString(),mu[1].toString()]);
 }
 const cutoffGain=times(gamma,integral(k,a,sub(zero,a),mul(a,add(one,a)),zero));
 const cutoffRestart=times(gamma,integral(k,a,zero,scale(add(one,sq(a)),1,2),zero));
 G=plus(G,cutoffGain);R=plus(R,cutoffRestart);
 const supremum=add(R[1],scale(mul(gamma,sub(sq(a),sq(k))),1,2));
 check(sub(Q(3,10),supremum)[0]>0n);
 const q=[div(G[0],sub(one,R[0])),div(G[1],sub(one,R[1]))];
 const fmt=x=>[enclose(x[0],true),enclose(x[1],false)];
 return {unit:'1000000000000000',thetaThousandthsAndMuRational:records,exactSubHalfProbability:fmt(mass),reward:fmt(G),restart:fmt(R),entropy:fmt(q),denominator:fmt(plus(interval(one),q)),operatorNormUpper:enclose(supremum,false),originalRootVerdict:null};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(),null,2));