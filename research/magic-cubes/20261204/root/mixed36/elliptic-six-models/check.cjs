"use strict";

const R=16889935468n, eta=[0n,1n,0n];
const scalar=x=>[BigInt(x),0n,0n];
const sub=(x,y)=>x.map((v,i)=>v-y[i]);
function mul(x,y){
  const a=[0n,0n,0n,0n,0n];for(let i=0;i<3;i++)for(let j=0;j<3;j++)a[i+j]+=x[i]*y[j];
  return [a[0]+R*a[3],a[1]+R*a[4],a[2]];
}
function power(x,n){let z=scalar(1);while(n){if(n%2)z=mul(z,x);x=mul(x,x);n=Math.floor(n/2);}return z;}
const equal=(a,b)=>a.every((v,i)=>v===b[i]);
function factors(n){const out=[];for(let p=2n;p*p<=n;p++)if(n%p===0n){let v=0;while(n%p===0n){n/=p;v++;}out.push([p,v]);}if(n>1n)out.push([n,1]);return out;}
function verify(h){
  const w=sub(eta,scalar(h)),beta=mul(scalar(108),power(eta,2));
  const b=mul(scalar(-h),mul(power(eta,2),power(w,3)));
  const x=mul(eta,w),y=mul(eta,power(w,2));
  const hk=scalar(108n*R),hdelta=sub(hk,mul(scalar(h),beta));
  if(!equal(sub(power(y,2),power(x,3)),b))throw Error("curve equation");
  if(!equal(mul(power(beta,2),x),mul(hk,hdelta)))throw Error("marked x");
  if(!equal(mul(power(beta,3),y),mul(hk,power(hdelta,2))))throw Error("marked y");
  if(!equal(mul(power(beta,6),b),mul(scalar(-h),mul(beta,mul(power(hk,2),power(hdelta,3))))))throw Error("scale");
  const vals=new Map();
  for(const [q,t] of [[h,3],[R,2],[R-h**3n,3]])for(const [p,e]of factors(q))vals.set(String(p),(vals.get(String(p))||0)+e*t);
  const fact=[...vals].sort((a,b)=>Number(a[0])-Number(b[0]));
  const format=a=>a.map(String);
  return {m:Number(6n*h),h:Number(h),b:format(b),x:format(x),y:format(y),
    normBAbsoluteFactors:fact,maxNormExponent:Math.max(...fact.map(t=>t[1]))};
}
console.log(JSON.stringify({basis:["1","eta","eta^2"],radicand:String(R),models:[verify(57n),verify(868n)]},null,2));
