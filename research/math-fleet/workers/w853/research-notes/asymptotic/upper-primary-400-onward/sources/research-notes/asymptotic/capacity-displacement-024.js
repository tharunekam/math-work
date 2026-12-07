"use strict";
// Exact rational replay of the finite constants in cutoff-28000000.md.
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
function bounds(N,z){
 const m=q("2.56"),l=q("1.075"),e=q("1.10"),D=q("4.14"),v=div(z,N),rt=upperRoot(v,2),mix=div(mul(m,D,z),N);
 const lo=sub(1,mix),hi=add(1,mix,mul(2,m,e,".656",pow(upperRoot(v,3),2)));
 const raw=greater(mul(div(pow(l,2),8),sub(1,q(4,N*N))),sub(".38",mul(2,upperRoot(2,2),pow(m,2),rt)));
 const B=div(raw,hi),R=div(hi,lo),den=sub(1,mul(R,sub(1,B)));less("oscillation denominator at "+N+"/"+q(z).join("/"),0,den);
 const X=div(mul(R,B),den);
 return {lo,hi,raw,X,vmin2:inv(mul(hi,X)),vmax2:div(X,lo)};
}
function expLower(x,n){let term=q(1),sum=q(1);for(let k=1;k<=n;k++){term=div(mul(term,x),k);sum=add(sum,term);}return sum;}
const tracked=[];
for (const [oldBound,newBound,scaleFloor] of [[6,".81",".567"],[".81",".27",".984"],[".27",".24","1.045"]]){
 const u=bounds(3000n,oldBound);less("scale minimum when q≤"+oldBound,pow(scaleFloor,2),mul(pow("1.075",2),u.vmin2));
 less("capacity covers q≥"+newBound,"1.29",expLower(mul(newBound,sub(pow(scaleFloor,2),q(1,256))),10));tracked.push([oldBound,newBound,scaleFloor]);
}
const X=bounds(10000n,".24");less("small-case scale minimum",pow("1.06",2),mul(pow("1.075",2),X.vmin2));
less("small-case scale maximum",mul(pow("2.56",2),X.vmax2),pow("2.58",2));
less("endpoint",mul(pow("1.10",2),X.vmax2),pow("1.11",2));
less("overlap after scaling",".284",mul(X.raw,X.vmin2));less("largest scaled entry",mul(add("1.78",mul(pow("2.56",2),upperRoot(".24",2))),X.vmax2),"5.08");
console.log(JSON.stringify({intermediateCuts:tracked,checks},null,2));
