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
function verify(N0,alphaRaw){
 const N=BigInt(N0),sigma=q("1.391"),l=q("1.0836"),s=q("1.724"),alpha=q(alphaRaw,1000000000n);
 const prec=10000000n,up=x=>{const [a,b]=x;return q((a*prec+b-1n)/b,prec);};
 const min=(a,b)=>sub(a,b)[0]<=0n?a:b,max=(a,b)=>sub(a,b)[0]>=0n?a:b;
 function switching(r){const m=N-BigInt(r)-1n;
   return up(div(mul(699n,24,sigma),mul(pow(l,4),q(m,N),q(m-1n,N),q(m-2n,N))));}
 let gr=switching(180);const gamma=[],K=[q(0)],h=[],mid=[],R=12;
 for(let r=179;r>=1;r--){
  const u=mul(r,s),x=div(u,N);
  less("retained mass at "+r,0,sub(1,x));
  gr=min(switching(r),up(div(add(u,mul(add(sub(1,alpha),x),gr)),sub(1,x))));
  if(r<=R){gamma[r]=gr;const p=sub(1,div(mul(sigma,q(r*(r-1),2)),N));
   less("distinct samples at "+r,0,p);
   K[r]=up(mul(N,sub(div(pow(add(1,div(gr,N)),r),p),1)));
   h[r]=up(div(add(mul(gr,add(1,div(K[r],N))),mul(r,s)),2));mid[r]=add(K[r],mul(r,s));}
 }
 for(let pass=0;pass<8;pass++){
  for(let r=1;r<=R;r++){
   const missing=mul(r-1,s),p=sub(1,div(missing,N)),d=div(add(K[r-1],missing),p);
   K[r]=min(K[r],up(min(add(d,mul(gamma[r],add(1,div(d,N)))),add(d,mul(2,h[r]),mul(r,s)))));
   mid[r]=min(mid[r],up(add(h[r],div(add(K[r-1],max(missing,mul(r,sigma))),p))));
  }
  for(let r=R-1;r>=1;r--){
   const cross=add(".227873",mul(r-1,".752489"));
   const holes=div(mul(r,s,add(mid[r+1],mul(r+1,s))),N);
   h[r]=min(h[r],up(add(mul(sub(1,alpha),h[r+1]),div(add(cross,holes),2))));
  }
 }
 const out=x=>{const[a,b]=x;return Number((a*prec+b-1n)/b)/1e7;};
 return {minimum:N0,maximum:699,entryUpper:out(s),K1:out(K[1]),K2:out(K[2]),h2:out(h[2]),minimumRawOverlap:String(alphaRaw)};
}
module.exports={verify};
if(require.main===module){
 const profile=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8")),shape=require("./interpolation-shape"),rows=[];
 for(const N of [400,425,450,475,500,550,600])rows.push(verify(N,shape.verify(profile,N,0).minimumRawOverlap));
 console.log(JSON.stringify(rows,null,2));
}
