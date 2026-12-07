"use strict";
// Static capacity lower bound with finite-scale and raw-overlap enclosures.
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
function greater(a,b){return sub(a,b)[0]>0n?a:b;}
function bounds(N,z,geom){
 const m=q("2.542"),l=q("1.0836"),e=q("1.0843"),D=q("3.923"),v=div(z,N),rt=upperRoot(v,2),mix=div(mul(m,D,z),N);
 const lo=sub(1,mix),hi=add(1,mix,mul(2,m,e,".656",pow(upperRoot(v,3),2)));
 const raw=greater(mul(div(pow(l,2),8),sub(1,q(4,N*N))),sub(".38",mul(m,add(upperRoot(mul(2,"3.644",v),2),mul(D,v)))));
 const B=div(greater(raw,q(geom.minimumRawOverlap,1000000000n)),hi),R=div(hi,lo),den=sub(1,mul(R,sub(1,B)));less("oscillation denominator at "+N+"/"+q(z).join("/"),0,den);
 const X=div(mul(R,B),den);
 return {lo,hi,raw,X,vmin2:inv(mul(hi,X)),vmax2:div(X,lo)};
}
function expLower(x,n){let term=q(1),sum=q(1);for(let k=1;k<=n;k++){term=div(mul(term,x),k);sum=add(sum,term);}return sum;}


function verify(profile,shape){
 const records=[];
 for(const [N,H,pairs] of [[550,"1.195838",[[466,200,950],[200,171,1025],[171,169,1032]]],
                           [600,"1.195569",[[466,194,962],[194,169,1031]]]]){
   less("global scale gain "+N,H,expLower(mul(q(466,1000),sub(pow(".625",2),q(1,256))),10));
   for(const [cap,target,floor] of pairs){
      const geometry=shape.verify(profile,N,cap),b=bounds(BigInt(N),q(cap,1000),geometry);
      less("minimum scale "+N+" "+cap,pow(q(floor,1000),2),mul(pow("1.0836",2),b.vmin2));
      less("logarithmic capacity gain "+N+" "+target,H,expLower(mul(q(target,1000),sub(pow(q(floor,1000),2),q(1,256))),10));
      records.push({minimumOrder:N,upperOrder:699,upper:cap+"/1000",lower:target+"/1000",scaleFloor:floor+"/1000",geometry});
   }
 }
 return {records,checks};
}
module.exports={verify};
if(require.main===module){
 const p=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"));
 console.log(JSON.stringify(verify(p,require("./interpolation-shape")),null,2));
}
