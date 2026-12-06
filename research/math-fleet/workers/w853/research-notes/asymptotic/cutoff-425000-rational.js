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

const N=425000n,m=q("2.649"),l=q("1.028"),edge=q("1.134"),s=8,D=36,D1=q("9.96"),rt=q("1.414214"),rho=q(".0037574"),A=q("42.04"),B=q("19.85"),F=mul(m,rt);
less("root two",2,pow(rt,2));less("root six over N",q(6,N),pow(rho,2));
function expUpper(x){const term2=div(pow(x,2),2);return add(1,x,div(term2,sub(1,div(x,3))));}
less("barrier max",mul("2.57",expUpper(".03")),m);less("barrier min",mul(l,expUpper(".03")),"1.06");less("barrier endpoint",mul("1.10",expUpper(".03")),edge);
const al=sub(div(".38",expUpper(".06")),mul(2,rt,pow(m,2),rho));
less("overlap",".28329",al);
const den=sub(1,mul(rt,pow(m,2),rho)),av=div(mul(pow(m,2),add(m,edge)),den);
less("scale derivative",div(mul(pow(m,2),add(m,mul(2,edge))),den),D);
const cbr=q(".02417");less("cube root of displacement",q(6,N),pow(cbr,3));const forc=mul(add(1,div(2,al)),add(div(mul(6,m,av),N),mul(2,m,edge,".656",pow(cbr,2))));
less("continuation",forc,".027");less("variation",div(mul(pow(m,3),add(".5",mul(2,rho))),sub(1,mul(2,pow(m,2),rho))),D1);
less("column constant",add(pow(m,2),div(D,l)),A);less("column fluctuation",mul(2,rt,pow(m,2)),B);
const cut=q(2,651);less("truncation",651n**2n,N);less("recursive overlap",div(add(sub(1,al),cut),sub(1,cut)),".722");less("additive constant",div(8,sub(1,cut)),"8.03");
less("recursion tail",mul(2,N,pow(div(mul(8,N),pow(l,2)),2)),pow(q(1000,722),157));
const K=[0,107,278,515,818,1188],gam=[0,105,134,163,192,221],h=[q(0),q(0),q("75.05"),q("93.61"),q("112.20"),q("110.82")],v=q(".278");
for(let r=1;r<=5;r++){less("ratio "+r,add(1,mul("8.03",add(div(r,v),div(".722",pow(v,2))))),gam[r]);less("omitted "+r,mul(N,sub(div(pow(add(1,q(gam[r],N)),r),sub(1,q(4*r*(r-1),N))),1)),K[r]);
if(r>=2)less("centered "+r,div(add(mul(gam[r],add(1,q(K[r],N))),r===5?0:r*s),2),h[r]);}
const T=add(div(mul(2,m,D,s),pow(l,2)),mul(2,pow(m,4)),mul(2,pow(m,3),D1));
less("squared row variation",T,1913);
const X=[add(div(D*s,l),pow(m,2)),add(mul(2,pow(m,4)),mul(rt,add(mul(2,pow(m,3),D),pow(m,4)),rho)),mul(24,pow(m,4))];
function expand(r,v0,v1,v2,term){let hh=h[r+1],bc=K[r+1]+(r+1)*s;
let p=[add(r*s*bc,mul(add(div(D,l),pow(m,2)),hh),T,(r*s)**2,mul(r-1,X[0])),
add(mul(2+2*r,pow(m,2),hh),mul(F,rho,add(mul(D,hh),mul(m,v0))),mul(r-1,X[1])),
add(mul(F,term?6:rho,m,v1),mul(r-1,X[2]))];if(!term)p.push(mul(F,rho,m,v2));return p;}
const a=expand(3,add(mul(h[5],A),4*s*K[5]),mul(h[5],B),0,true),p=expand(2,...a,false);
const bs=[add(mul(D,h[2]),mul(m,p[0])),...p.slice(1).map(x=>mul(m,x))],bh=K[2]+2*s;
const beta=mul("1.146",cbr);less("prefix square root",mul(2,".656"),pow("1.146",2));
const z=[add(div(mul(bh,add(mul(m,D1),pow(m,2))),N),mul(add(div(D1,l),pow(m,2)),h[2])),add(mul(2,bh,pow(m,2),beta),mul(2,pow(m,2),h[2],add(rho,beta)),mul(F,rho,bs[0])),...bs.slice(1).map(x=>mul(F,rho,x))];
const caps=[1254,746,192,56,186];z.forEach((e,i)=>less("coefficient "+i,e,caps[i]));
const nz=K[1]+2*s+1,res=add(mul(m,D1,nz),mul(pow(m,2),add(...z.map((x,i)=>div(x,i+1))))),lost=add(mul(pow(m,2),nz),mul(add(pow(m,2),mul(m,D1)),s));
const w=add(mul(2,pow(m,4)),mul(2,pow(m,3),D1)),u=add(mul(4,pow(m,6)),mul(3,pow(m,5),D1));
less("adverse normalized error",add(div(add(res,lost,w),N),div(u,N*N)),".0403");less("capacity surplus",".0403",q(11,256));
console.log(JSON.stringify({threshold:String(N),checks},null,2));
