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
const N=28000000n,m=q("2.8"),l=q(".715"),rho=q(".00103510"),rt=q("1.414214"),D=67,D1=q("11.21"),A=102,B=q("22.18");
less("sqrt2",2,pow(rt,2));less("rho squared",q(30,N),pow(rho,2));
const alp=mul(div(pow(l,2),8),sub(1,q(4,N*N)));
less("row overlap",".0639",alp);less("centered inverse",add(1,div(2,alp)),"32.30");
less("log barrier upper scale",mul(q(8,3),div(1,sub(1,".047"))),m);
less("log barrier lower scale",l,mul(q(3,4),add(sub(1,".047"),div(pow(".047",2),2),mul(q(-1,6),pow(".047",3)))));
less("scale differences",div(mul(3,pow(m,3)),sub(1,mul(rt,pow(m,2),rho))),D);
const r2=q(".00010472");less("two-thirds bound",pow(q(30,N),2),pow(r2,3));
less("scale continuation",mul("32.30",add(div(mul(30,m,D),N),mul(2,pow(m,2),".656",r2))),".0413");
less("spatial total variation",div(mul(pow(m,3),add(".5",mul(2,rho))),sub(1,mul(2,pow(m,2),rho))),D1);
less("column constant",add(div(D,l),pow(m,2)),A);less("column linear",mul(2,rt,pow(m,2)),B);
const cut=q(2,5291);less("truncation square",5291n**2n,N);less("contraction",div(add(sub(1,alp),cut),sub(1,cut)),q(15,16));less("recursive additive",div(8,sub(1,cut)),"8.01");
less("terminal tail",mul(2,pow(div(mul(8,N),pow(l,2)),2),N),pow(q(16,15),1318));
const gam=[2052,2180,2308,2437],K=[2054,4370,6950,9800];
for(let r=1;r<=4;r++){less("ratio "+r,add(1,mul("8.01",16,r+15)),gam[r-1]);less("common minors "+r,mul(N,sub(div(pow(add(1,q(gam[r-1],N)),r),sub(1,q(4*r*(r-1),N))),1)),K[r-1]);}
const h2=1099,h3=1167,h4=1219;
for(const [r,h,offset] of [[2,h2,16],[3,h3,24],[4,h4,0]])less("centered minor "+r,div(add(mul(gam[r-1],add(1,q(K[r-1],N))),offset),2),h);
const T0=8950;less("squared row norm",add(div(mul(2,m,D,8),pow(l,2)),mul(2,pow(m,4)),mul(2,pow(m,3),D)),T0);
const j0=add(mul(h4,A),24*K[3]),j1=mul(h4,B),y0=add(D*h3,mul(m,j0)),y1=mul(m,j1);
const p0=add(16*6975,div(D*h3,l),mul(pow(m,2),h3),8*A,T0,128),p1=add(mul(6,pow(m,2),h3),mul(rt,m,rho,y0)),p2=mul(30,rt,m,y1),p3=mul(8,B);
const b0=add(D*h2,mul(m,p0)),b1=mul(m,p1),b2=mul(m,p2),b3=mul(m,p3);
const z=[add(8*4387,div(mul(D1,h2),l),mul(pow(m,2),h2)),add(mul(4,pow(m,2),h2),mul(rt,m,rho,b0)),mul(rt,m,add(mul(rho,b1),mul(30,b3))),mul(rt,m,rho,b2)];
const lim=[60950,37530,59710,103220];z.forEach((x,i)=>less("band coefficient "+i,x,lim[i]));
less("integrated residual",add(mul(m,D1,2063),mul(pow(m,2),add(T0,...lim.map((v,i)=>q(v,i+1))))),1119000);
less("lost endpoint",mul(pow(m,2),2063),16200);
less("weighted square",add(mul(2,pow(m,4)),mul(2,pow(m,3),D)),3070);
less("weighted cube",add(mul(3,pow(m,6)),mul(3,pow(m,5),D)),36600);
less("integrated adverse bound",add(q(1119000+16200+3070,N),q(36600,N*N)),".04066");
less("positive surplus",".04066",q(11,256));
console.log(JSON.stringify({threshold:String(N),checks},null,2));
