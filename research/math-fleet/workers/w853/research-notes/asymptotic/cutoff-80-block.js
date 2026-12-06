"use strict";
const {bounds}=require("./permutation-dual-capacity-80");
const {verify:cutGeometry}=require("./cut-sign-geometry");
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
 const N=80,U=89,geom=cutGeometry(N,U);if(geom.cutUpper> -454000000||geom.adjacentDifferenceUpper>28820000000)throw Error("signed cut geometry");
 const shelves=[];for(const [cap,lo,gain] of [[80,75,1387],[100,80,1387],[126,100,1402]]){
  const high=q(cap,1000),g=shape.verify(profile,N,cap),encl=bounds(BigInt(N),high,g);
  if(!encl.square)throw Error("finite scale square");
  const op=add(q(".501"),upperRoot(div(mul(q("25.550"),high),N),2));
  const y=div(encl.square,N),corr=mul(op,add(mul(2,upperRoot(y,2)),y));
  const a=sub(".454",add(div(mul("14.41",high),N),corr));
  less("positive odd trimmed cut",q(2,N),a);
  const raw=add(1,div(pow(sub(a,q(2,N)),2),2));
  const adj=mul(raw,expLower(mul(q(lo,1000),sub(q(gain,1000),q(1,256))),7));
  less("reflection block cutoff "+lo,q("1.19241"),adj);
  const floor=x=>Number(x[0]*10000000n/x[1])/1e7;
  shelves.push({cap,lo,normalizedLower:floor(raw),adjustedLower:floor(adj),signedCutMagnitudeLower:floor(a)});
 }return {orders:[N,U],qInterval:[".075",".126"],shelves};
}
module.exports={verify};
