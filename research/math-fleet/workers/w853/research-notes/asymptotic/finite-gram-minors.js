"use strict";
// Moving-minor constants on 500 through 699 using the finite natural Gram enclosures.
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function q(x,den=1n){if(Array.isArray(x))return x;let s=String(x),[a,b=""]=s.split(".");let n=BigInt(a+b),d=10n**BigInt(b.length)*BigInt(den),g=gcd(n,d);return[n/g,d/g];}
function add(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*d+b*c,b*d),[0n,1n]);}
function mul(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*c,b*d),[1n,1n]);}
function inv(x){const[a,b]=q(x);return q(b,a);}
function sub(a,b){return add(a,mul(-1,b));}
function div(a,b){return mul(a,inv(b));}
function pow(a,k){const[b,c]=q(a);return q(b**BigInt(k),c**BigInt(k));}
const checks=[];function less(name,u,v){const[x,y]=sub(v,u);if(x<=0n||y<=0n)throw Error(name);checks.push(name);}
function upperRoot(x,k){const [a,b]=q(x),d=10000000000n,k0=BigInt(k);let hi=d,lo=0n;while(hi**k0*b<a*d**k0)hi*=2n;while(hi-lo>1n){const mid=(hi+lo)/2n;if(mid**k0*b>=a*d**k0)hi=mid;else lo=mid;}return q(hi,d);}


function envelope(lower,thousandths,geometry,part,parts){
const tmax=q(part,parts),tmin=q(part-1,parts);
const N=BigInt(lower),upper=699n,z=q(thousandths,1000),rho=upperRoot(div(z,N),2),rt=upperRoot(2,2),small=upperRoot(z,2),m0=q("2.542"),l0=q("1.0836"),e0=q("1.0843");
const E=div(mul(m0,"3.923",z),N),lo=sub(1,mul(tmax,E)),hi=add(1,mul(tmax,E),mul(tmax,2,m0,e0,".656",pow(upperRoot(div(z,N),3),2)));
const Braw=q(geometry.minimumRawOverlap,1000000000n),Sraw=q(geometry.maximumRawEntry,1000000000n),B=div(Braw,hi),rr=div(hi,lo),ratio=div(mul(rr,B),sub(1,mul(rr,sub(1,B))));
const vm2=div(ratio,lo),vl2=inv(mul(hi,ratio)),vm=upperRoot(vm2,2);
const unit=10000000n;
function up(x){const[a,b]=x;if(a<0n)throw Error("negative quantity");return q((a*unit+b-1n)/b,unit);}
function down(x){const[a,b]=x;return q(a*unit/b,unit);}
const l=down(div(l0,upperRoot(inv(vl2),2))),m=up(mul(m0,vm)),edge=up(mul(e0,vm));
const s=up(mul(Sraw,vm2)),alpha=down(mul(Braw,vl2)),v2=up(mul("3.644",vm2));
const natDev=upperRoot(".391",2);
const upperChange=sub(vm2,1), lowerChange=sub(1,vl2);
const scaleChange=sub(upperChange,lowerChange)[0]>=0n?upperChange:lowerChange;
const move=up(add(mul(upperRoot("1.391",2),scaleChange),mul(tmax,vm2,pow(m0,2),rt,rho)));
const sigma=up(add(1,pow(add(natDev,move),2)));
const D=up(div(add(mul("3.923",pow(vm,3)),mul(tmax,2,pow(m,2),edge,small)),sub(1,mul(tmax,rt,pow(m,2),rho))));
const D1=up(div(add(mul("2.917",pow(vm,3)),mul(tmax,2,pow(m,2),edge,rho)),sub(1,mul(tmax,2,pow(m,2),rho))));
const A=up(add(pow(m,2),div(D,l))),bb=up(mul(2,rt,pow(m,2))),F=mul(rt,m);
const least=(a,b)=>sub(a,b)[0]<0n?a:b;
function switching(r){
  const M=N-BigInt(r)-1n; // one retained matching edge is distinguished
  // floor(k/2) >= (k-1)/2, sum of (k-1)(M-k) is M(M-1)(M-2)/6.
  const tail=mul(q(M,N),q(M-1n,N),q(M-2n,N));
  return up(mul(upper,div(mul(24,sigma),mul(pow(l,4),tail))));
 }
 let gr=switching(180);
const gamma=[],K=[0],h=[0];
for(let r=179;r>=1;r--){
 const u=least(mul(s,r),mul(vm2,add(mul("1.78",r),mul(tmax,pow(m0,2),upperRoot(mul(2,r,z),2)))));
 const x=div(u,N);if(sub(1,x)[0]<=0n)throw Error("nonpositive omitted mass");
 gr=least(switching(r),up(div(add(u,mul(add(sub(1,alpha),x),gr)),sub(1,x))));
 if(r<=12){gamma[r]=gr;const raw=div(pow(add(1,div(gr,N)),r),sub(1,div(mul(sigma,q(r*(r-1),2)),N)));
 K[r]=up(mul(N,sub(raw,1)));if(r>=2)h[r]=up(div(add(mul(gr,add(1,div(K[r],N))),r===5?0:mul(r,s)),2));}
}
// Center M_r - 1 minus its incident entries before taking a global oscillation.
const R=12,centered=Array(R+1),mid=Array(R+1); for(let i=1;i<=R;i++){mid[i]=add(K[i],mul(i,s));centered[i]=div(add(mul(gamma[i],add(1,div(K[i],N))),mul(i,s)),2);}
function high(a,b){return sub(a,b)[0]>=0n?a:b;}
for(let pass=0;pass<8;pass++){
 for(let r=1;r<=R;r++){
  const missing=mul(r-1,s),p=sub(1,div(missing,N));
  const biased=div(add(K[r-1],missing),p);
  const fromRatio=add(biased,mul(gamma[r],add(1,div(biased,N))));
  const fromCentered=add(biased,mul(2,centered[r]),mul(r,s));K[r]=least(K[r],up(least(fromRatio,fromCentered)));
  const offset=div(add(K[r-1],high(missing,mul(r,sigma))),p);
  mid[r]=least(mid[r],up(add(offset,centered[r])));
 }
 for(let r=R-1;r>=1;r--){
  const extra=add(mul(4,natDev,move),mul(2,pow(move,2)));
  const diag=least(sub(sigma,1),add(".227873",extra));
  const osc=least(least(sub(sigma,pow(alpha,2)),mul(2,sub(sigma,1))),add(".752485",extra));
  const cross=add(diag,mul(r-1,osc));
  const holes=div(mul(r,s,add(mid[r+1],mul(r+1,s))),N);
  centered[r]=least(centered[r],up(add(mul(sub(1,alpha),centered[r+1]),div(add(cross,holes),2))));
 }
}
for(let r=2;r<=4;r++)h[r]=least(h[r],centered[r]);
h[5]=least(h[5],up(add(centered[5],mul(q(5,2),s))));
const fifthMid=least(K[5],up(add(div(add(K[4],mul(4,s)),sub(1,div(mul(4,s),N))),h[5])));
const T=add(div(mul(2,m,D,s),pow(l,2)),mul(2,pow(m,4)),mul(2,pow(m,3),D1));
const X=[add(div(mul(D,s),l),pow(m,2)),add(mul(2,pow(m,4)),mul(rt,add(mul(2,pow(m,3),D),pow(m,4)),rho)),mul(4,z,pow(m,4))];
function expand(r,v,end){const H=h[r+1],bc=mid[r+1];
 const p=[add(mul(r,s,bc),mul(add(div(D,l),pow(m,2)),H),T,mul(r*r,pow(s,2)),mul(r-1,X[0])),add(mul(2+2*r,pow(m,2),H),mul(F,rho,add(mul(D,H),mul(m,v[0]))),mul(r-1,X[1])),add(mul(F,end?z:rho,m,v[1]),mul(r-1,X[2]))];if(!end)p.push(mul(F,rho,m,v[2]));return p;}
const P=expand(2,expand(3,[add(mul(h[5],A),mul(4,s,fifthMid)),mul(h[5],bb)],true),false);
const b=[add(mul(D,h[2]),mul(m,P[0])),...P.slice(1).map(x=>mul(m,x))],bh=mid[2],beta=mul(upperRoot("1.312",2),upperRoot(div(z,N),3)),m2=pow(m,2);
// Global variation contributions keep the pointwise multiplier m². The remaining parts
// are pointwise in the spatial index and have band average at most v2.
const global0=add(div(mul(bh,add(mul(m,D1),m2)),N),div(mul(D1,h[2]),l));
const shaped=[add(mul(m2,global0),mul(v2,m2,h[2])),
 add(mul(m2,2,m2,h[2],rho),mul(v2,add(mul(2,bh,m2,beta),mul(2,m2,h[2],beta),mul(F,rho,b[0])))),
 ...b.slice(1).map(x=>mul(v2,F,rho,x))];
const nz=add(least(add(K[1],mul(2,s)),mul(2,centered[1])),div(pow(s,2),N)),res=add(mul(m,D1,nz),add(...shaped.map((x,i)=>div(x,i+1)))),
 lost=add(mul(m,edge,nz),mul(add(mul(m,edge),mul(m,D1)),s)),wrong=mul(4,pow(m,3),tmax,rho,add(D1,edge)),w=least(add(mul(2,pow(m,4)),mul(2,pow(m,3),D1)),add(mul(m2,v2),mul(2,m2,wrong),pow(wrong,2))),u=add(mul(4,pow(m,6)),mul(3,pow(m,5),D1));

const constantTerms=add(mul(m,D1,nz),lost,w,div(u,N));
const integratedInterior=shaped.map((val,i)=>mul(div(val,i+1),sub(pow(tmax,i+1),pow(tmin,i+1))));
return {interior:div(add(...integratedInterior),N),constant:div(constantTerms,N),l};
}
function verify(lower,thousandths,geometries){
 const intervals=geometries.length,rows=geometries.map((geom,j)=>envelope(lower,thousandths,geom,j+1,intervals));
 const last=rows[rows.length-1],interior=add(...rows.map(row=>row.interior)),exterior=div(add(...rows.map(row=>row.constant)),intervals),total=add(interior,exterior);
 function ceiling(x){const [a,b]=q(x);return Number((a*10000000n+b-1n)/b)/1e7;}
 const gain=pow(last.l,2);
 return {minimumOrder:lower,maximumOrder:699,displacementBound:thousandths/1000,intervals,interiorAtMost:ceiling(interior),exteriorAtMost:ceiling(exterior),errorAtMost:ceiling(total),capacityAtLeast:Number(gain[0]*10000000n/gain[1])/1e7,comparisonVerified:sub(gain,add(total,q(1,256)))[0]>0n};
}
module.exports={verify};

if(require.main===module){
 const fs=require("node:fs"),shape=require("./interpolation-shape");
 const profile=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 const boxes=Array.from({length:8},(_,i)=>shape.verify(profile,600,10,i+1,8));
 const bound=verify(600,10,boxes);
 if(!bound.comparisonVerified)throw Error("small-displacement comparison");
 console.log(JSON.stringify({bound,boxes},null,2));
}
