"use strict";
// Exact rational scale bounds for every path order at least 21.
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function q(x,den=1n){if(Array.isArray(x))return x;let s=String(x),[a,b=""]=s.split(".");let n=BigInt(a+b),d=10n**BigInt(b.length)*BigInt(den),g=gcd(n,d);return[n/g,d/g];}
function add(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*d+b*c,b*d),[0n,1n]);}
function mul(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*c,b*d),[1n,1n]);}
function inv(x){const[a,b]=q(x);return q(b,a);}
function sub(a,b){return add(a,mul(-1,b));}
function div(a,b){return mul(a,inv(b));}
function pow(a,k){const[b,c]=q(a);return q(b**BigInt(k),c**BigInt(k));}
const checks=[];function less(name,u,v){const[x,y]=sub(v,u);if(x<=0n||y<=0n)throw Error(name);checks.push(name);}


function min(a,b){return sub(a,b)[0]<0n?a:b;}
function max(a,b){return sub(a,b)[0]>0n?a:b;}
const units=1000000n;
function roundBound(x,upper=false){const [a,b]=q(x);if(a<0n)throw Error("negative bound");return q((a*units+(upper?b-1n:0n))/b,units);}
function run(){
 const N=21n,squaredOrder=N*N,xi=sub(1,q(1,squaredOrder));let weakest=q(1),worstCell=-1,uniformOrEmpty=0;
 for(let j=0;j<600;j++){
  const c=q(200+j,200),C=q(201+j,200);
  let U=q(1),t=roundBound(div(sub(1,div(pow(C,2),squaredOrder)),4)),theta=q(0);
  for(let step=0;step<14;step++){
   if(sub(theta,1)[0]>=0n)break;
   const mass=sub(1,theta),cap=sub(C,theta);
   const row=add(div(mul(theta,xi),4),div(pow(mass,2),mul(4,cap)),mul(-1,div(cap,4n*squaredOrder)));
   t=max(t,roundBound(mul(c,row)));
   const pair=add(div(mul(pow(theta,2),xi),3),div(mul(theta,mass,xi),2),div(pow(mass,3),mul(3,cap)),mul(-1,div(mul(cap,mass),3n*squaredOrder)));
   t=max(t,roundBound(pair));
   U=min(U,roundBound(sub(1,add(div(mul(theta,xi),4),div(pow(mass,2),mul(4,cap)))),true));
   theta=max(theta,roundBound(div(t,U)));
  }
  if(sub(theta,1)[0]>=0n){uniformOrEmpty++;continue;}
  const squared=div(t,pow(U,2));if(sub(squared,weakest)[0]<0n){weakest=squared;worstCell=j;}
 }
 less("global lower scale",pow(".625",2),weakest);
 function expLower(x){let total=q(1),term=q(1);for(let k=1;k<=8;k++){term=div(mul(term,x),k);total=add(total,term);}return total;}
 const gain=sub(pow(".625",2),q(1,256));
 less("orders at least 21, displacement at least .55 n^2","1.236",expLower(mul(".55",gain)));
 less("orders at least 1000, displacement at least .495 n^2","1.210013",expLower(mul(".495",gain)));
 return {minimumOrder:21,cells:600,iterations:14,uniformOrEmpty,weakestCellLower:(200+worstCell)+"/200",verifiedMinimumScale:"5/8",lowerBoundSquared:weakest.map(String),checks};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
