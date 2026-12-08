"use strict";
const {cubeFloor,torusLimit}=require("./torus-fiber-caps.js");
function floorSqrt(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function weilBox(M,d,p){
 p=BigInt(p);const m=BigInt(M),v=BigInt(d);
 if((p-1n)%m||(p-1n)%v)return null;
 const I=(p-1n)/m,J=(p-1n)/v,E=I*J,G=gcd(I,J);
 function upper(g,c){const coeff=(2n*g+2n)*E-4n*G+2n*c;if(coeff<0n)throw Error("negative genus bound");return (c*(p+1n)+floorSqrt(coeff*coeff*p))/E;}
 const a=upper(1n,1n),b=p%4n===3n?0n:1n+upper(0n,I%2n===0n&&J%2n===0n?2n:1n),z=a>b?a:b,t=2n*(m<v?m:v);return Number(z<t?z:t);
}
function parameters(a,b,p){
 const root=(num,den)=>{const t=cubeFloor(num/den);return t>0n?t:1n;};
 const h=root(b*b,2n*a),k=root(a*a,2n*b),cost=a*h+b*k;
 function candidates(v){if(cost>=p)v=v*(p-1n)/cost;const set=new Set([1n]);
  for(const [n,d] of [[1n,2n],[3n,4n],[1n,1n],[5n,4n],[3n,2n],[2n,1n]])for(const off of [-1n,0n,1n]){const t=v*n/d+off;if(t>0n)set.add(t);}
  return [...set];}
 return [candidates(h),candidates(k)];
}
function wronskianBox(M,d,prime){
 const p=BigInt(prime),A=2n*BigInt(M),B=2n*BigInt(d);
 if(d%2===0||p<=5n||BigInt(M)%p===0n||BigInt(d)%p===0n)throw Error("invalid odd-y box");
 let best=BigInt(Math.min(2*M,2*d,torusLimit(M,d,p)));
 for(const [a,b] of [[A,B],[B,A]]){const [hs,ks]=parameters(a,b,p);for(const h of hs)for(const k of ks){
  if(a*h+b*k>=p||(a<=k&&b<=h))continue;const H=h*k+h+k,t=((h+2n*k)*a+k*b+2n*H*(H-1n))/H;if(t<best)best=t;
 }}
 return Number(best);
}
function makeBoxCaps(){
 const cache=new Map();
 function box(M,d,p,exact){const key=[M,d,p,exact].join(",");if(cache.has(key))return cache.get(key);
  let z=wronskianBox(M,d,p);if(exact&&BigInt(p)<=16n*BigInt(Math.max(M,d))**2n){const other=weilBox(M,d,p);if(other!==null)z=Math.min(z,other);}
  cache.set(key,z);return z;}
 return function cap(D,d,m,j,p,exact){
  function side(A){let z=Math.min(d,box(A,d,p,exact),Math.floor(box(2*m*D,d,p,exact)/2));
   if(m===3&&j%3!==0)z=Math.min(z,Math.floor(box(A,3*D,p,exact)/2),Math.floor(box(2*m*D,3*D,p,exact)/4));return z;}
  const s=side(D);let t=m===1?2*s:Math.min(2*s,side(3*D));
  if(m===3&&j%3===0&&d===D&&s%2)t=Math.min(t,2*s-1);
  return {side:s,joint:t};
 };}
module.exports={floorSqrt,weilBox,wronskianBox,makeBoxCaps};
