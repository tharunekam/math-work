"use strict";
const {bounds}=require("./permutation-dual-capacity-61");
const {verify:cutGeometry}=require("./weighted-orphan-cut");
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function q(x,den=1n){if(Array.isArray(x))return x;let s=String(x),[a,b=""]=s.split(".");let n=BigInt(a+b),d=10n**BigInt(b.length)*BigInt(den),g=gcd(n,d);return[n/g,d/g];}
function add(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*d+b*c,b*d),[0n,1n]);}
function mul(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*c,b*d),[1n,1n]);}
function inv(x){const[a,b]=q(x);return q(b,a);}
function sub(a,b){return add(a,mul(-1,b));}
function div(a,b){return mul(a,inv(b));}
function pow(a,k){const[b,c]=q(a);return q(b**BigInt(k),c**BigInt(k));}
const checks=[];function less(name,u,v){const[x,y]=sub(v,u);if(x<=0n||y<=0n)throw Error(name);checks.push(name);}

function expLower(x,n){let term=q(1),sum=q(1);for(let k=1;k<=n;k++){term=div(mul(term,x),k);sum=add(sum,term);}return sum;}

function upperRoot(x,k){const [a,b]=q(x),d=10000000000n,k0=BigInt(k);let hi=d,lo=0n;while(hi**k0*b<a*d**k0)hi*=2n;while(hi-lo>1n){const mid=(hi+lo)/2n;if(mid**k0*b>=a*d**k0)hi=mid;else lo=mid;}return q(hi,d);}

function verify(profile,shape){
 const first=61,last=69,geom=cutGeometry(first,last);
 const shelves=[];for(const [cap,lo,gain] of [[52,48,1393],[55,52,1406],[60,55,1406],[70,60,1412],[85,70,1413],[100,85,1418],[126,100,1408]]){
  const qh=q(cap,1000),ql=q(lo,1000),g=shape.verify(profile,first,cap),encl=bounds(BigInt(first),qh,g),diff=(a,b)=>sub(a,b)[0]>0n?a:b;
  if(!encl.square)throw Error("variance unavailable");
  const vhi=upperRoot(encl.vmax2,2),vlo=inv(upperRoot(inv(encl.vmin2),2)),t=diff(sub(vhi,1),sub(1,vlo));
  const minus=add(mul(t,"2.544",add("2.917","1.1"),qh),div(add(mul(encl.hi,encl.square),mul(pow("2.544",2),qh)),2));let worst=null,at=null;
  for(const v of geom.rows.filter(x=>x.order===64)){const n=BigInt(v.order),m=n/2n,K=q(v.normSquaredUpper,geom.unit),M=q(v.maxEntry,geom.unit),eta=upperRoot(div(mul("25.55",qh),n),2),u=div(encl.square,n),su=upperRoot(u,2);
   const error=add(div(mul(q(v.gradientMeanUpper,geom.unit),minus),n),mul(q(v.gradientDeviation,geom.unit),su),mul(".501",M,u),mul(eta,add(mul(add(M,upperRoot(K,2)),su),mul(M,u))));
   const beta=sub(add(q(v.baseLower,geom.unit),div(mul(q(v.minimumLag,geom.unit),qh),2n*n)),error);
   less("weighted odd test sign",0,beta);const a2=div(mul(n,pow(beta,2)),mul(2,K));
   let F=q(1),best=q(1);for(let j=0n;j<m;j++){const slope=div(F,2n*m-2n*j-1n),v=add(sub(F,mul(j,slope)),div(mul(slope,a2),add(1,slope)));best=diff(best,v);F=add(F,slope);}
   const z=mul(best,expLower(mul(ql,sub(q(gain,1000),q(1,256))),8));
   if(worst===null||sub(z,worst)[0]<0n){worst=z;at=[Number(n),v.orphan];}
  }less("weighted block lower at "+lo,q("1.19285"),worst);shelves.push({cap,lo,adjustedLower:Number(worst[0]*10000000n/worst[1])/10000000,attaining:at});
 }return {orders:[64,64],interval:[".048",".126"],shelves};
}
module.exports={verify};