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

const N=3000n,upper=10000n,z=q(".24"),rho=upperRoot(div(z,N),2),rt=upperRoot(2,2),small=upperRoot(z,2),m0=q("2.56"),l0=q("1.075"),e0=q("1.10");
const E=div(mul(m0,"4.14",z),N),lo=sub(1,E),hi=add(1,E,mul(2,m0,e0,".656",pow(upperRoot(div(z,N),3),2)));
const Braw=q(".3624"),B=div(Braw,hi),rr=div(hi,lo),ratio=div(mul(rr,B),sub(1,mul(rr,sub(1,B))));
const vm2=div(ratio,lo),vl2=inv(mul(hi,ratio)),vm=upperRoot(vm2,2);
const m=q("2.592"),l=q("1.058"),edge=q("1.114"),s=q("4.102"),alpha=q(".350"),D=q("12.72"),D1=q("3.66"),A=q("18.76"),bb=q("19.01"),F=mul(rt,m),v2=q("3.746"),sigma=q("2.14");
less("scale upper",mul(m0,vm),m);less("scale lower",pow(l,2),mul(pow(l0,2),vl2));less("edge scale",mul(e0,vm),edge);
less("entry upper",mul("4.001",vm2),s);less("overlap floor",alpha,mul(Braw,vl2));less("mean square upper",mul("3.65",vm2),v2);
less("row second moment",mul(pow(add(upperRoot("1.78",2),mul(pow(m0,2),rt,rho)),2),pow(vm2,2)),sigma);
less("site difference",div(add(mul("4.14",pow(vm,3)),mul(2,pow(m,2),edge,small)),sub(1,mul(rt,pow(m,2),rho))),D);
less("summed differences",div(add(mul("2.97",pow(vm,3)),mul(2,pow(m,2),edge,rho)),sub(1,mul(2,pow(m,2),rho))),D1);
less("smooth row difference",add(pow(m,2),div(D,l)),A);less("row variation",mul(2,rt,pow(m,2)),bb);
const unit=10000000n;function up(x){const[a,b]=x;return q((a*unit+b-1n)/b,unit);}
const least=(a,b)=>sub(a,b)[0]<0n?a:b;
let gr=up(mul(2,upper,pow(div(mul(s,upper),pow(l,2)),2)));
const gamma=[],K=[0,34,93,178,288,422],h=[0,0,q("27.23"),q("35.78"),q("44.63"),q("43.1")];
for(let r=139;r>=1;r--){
 const u=least(mul(s,r),mul(vm2,add(mul("1.78",r),mul(pow(m0,2),upperRoot(mul(2,r,z),2)))));
 const q0=div(u,N);gr=up(div(add(u,mul(add(sub(1,alpha),q0),gr)),sub(1,q0)));
 if(r<=5){gamma[r]=gr;const raw=div(pow(add(1,div(gr,N)),r),sub(1,div(mul(sigma,q(r*(r-1),2)),N)));less("omitted minor "+r,mul(N,sub(raw,1)),K[r]);if(r>=2)less("centered minor "+r,div(add(mul(gr,add(1,q(K[r],N))),r===5?0:mul(r,s)),2),h[r]);}
}
const T=add(div(mul(2,m,D,s),pow(l,2)),mul(2,pow(m,4)),mul(2,pow(m,3),D1));
const X=[add(div(mul(D,s),l),pow(m,2)),add(mul(2,pow(m,4)),mul(rt,add(mul(2,pow(m,3),D),pow(m,4)),rho)),mul(4,z,pow(m,4))];
function expand(r,v,end){const H=h[r+1],bc=add(K[r+1],mul(r+1,s));
 const p=[add(mul(r,s,bc),mul(add(div(D,l),pow(m,2)),H),T,mul(r*r,pow(s,2)),mul(r-1,X[0])),add(mul(2+2*r,pow(m,2),H),mul(F,rho,add(mul(D,H),mul(m,v[0]))),mul(r-1,X[1])),add(mul(F,end?z:rho,m,v[1]),mul(r-1,X[2]))];if(!end)p.push(mul(F,rho,m,v[2]));return p;}
const P=expand(2,expand(3,[add(mul(h[5],A),mul(4,s,K[5])),mul(h[5],bb)],true),false);
const b=[add(mul(D,h[2]),mul(m,P[0])),...P.slice(1).map(x=>mul(m,x))],bh=add(K[2],mul(2,s)),beta=mul(upperRoot("1.312",2),upperRoot(div(z,N),3)),m2=pow(m,2);
// Global variation contributions keep the pointwise multiplier m². The remaining parts
// are pointwise in the spatial index and have band average at most v2.
const global0=add(div(mul(bh,add(mul(m,D1),m2)),N),div(mul(D1,h[2]),l));
const shaped=[add(mul(m2,global0),mul(v2,m2,h[2])),
 add(mul(m2,2,m2,h[2],rho),mul(v2,add(mul(2,bh,m2,beta),mul(2,m2,h[2],beta),mul(F,rho,b[0])))),
 ...b.slice(1).map(x=>mul(v2,F,rho,x))];
const nz=add(K[1],mul(2,s),div(pow(s,2),N)),res=add(mul(m,D1,nz),add(...shaped.map((x,i)=>div(x,i+1)))),
 lost=add(mul(m2,nz),mul(add(m2,mul(m,D1)),s)),w=add(mul(2,pow(m,4)),mul(2,pow(m,3),D1)),u=add(mul(4,pow(m,6)),mul(3,pow(m,5),D1));
const err=add(div(add(res,lost,w),N),div(u,N*N));less("weighted adverse bound",err,"1.1");less("endpoint capacity surplus",add("1.1",q(1,256)),pow(l,2));
console.log(JSON.stringify({lower:String(N),upper:String(upper),errorUpperRoundedTo1e7:String(mul(up(err),unit)[0]),checks},null,2));
