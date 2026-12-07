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

const N=10000n,stop=425000n,m=q("2.58"),l=q("1.06"),edge=q("1.11"),s=q("5.08"),al=q(".284"),z=q(".24"),rt=q("1.414214"),rho=q(".004899"),dr=q(".49"),dn=26,D1=q("9.27"),F=mul(rt,m),A=32,B=19;
less("sqrt2",2,pow(rt,2));less("rho",div(z,N),pow(rho,2));less("max relative displacement",z,pow(dr,2));
less("scale difference",div(mul(pow(m,2),add(m,mul(2,edge,dr))),sub(1,mul(rt,pow(m,2),rho))),dn);
less("total scale variation",div(mul(pow(m,2),add(div(m,2),mul(2,edge,rho))),sub(1,mul(2,pow(m,2),rho))),D1);
less("column difference",add(pow(m,2),div(dn,l)),A);less("column rough variation",mul(2,rt,pow(m,2)),B);
const R=250,unit=1000000n;function up(x){const[a,b]=x;return q((a*unit+b-1n)/b,unit);}
let gam=up(mul(2,stop,pow(div(mul(s,stop),pow(l,2)),2)));const gs=[],K=[0,67,176,330,534,788],hh=[0,0,48,61,75,77];
for(let r=R-1;r>=1;r--){const qr=div(mul(s,r),N);
 gam=up(div(add(mul(s,r),mul(add(sub(1,al),qr),gam)),sub(1,qr)));
 if(r<=5){gs[r]=gam;const M=mul(N,sub(div(pow(add(1,div(gam,N)),r),sub(1,div(mul(s,q(r*(r-1),2)),N))),1));less("normalized minor "+r,M,K[r]);if(r>=2)less("centered minor "+r,div(add(mul(gam,add(1,q(K[r],N))),r===5?0:mul(r,s)),2),hh[r]);}
}
const T=add(div(mul(2,m,dn,s),pow(l,2)),mul(2,pow(m,4)),mul(2,pow(m,3),D1));
const X=[add(div(mul(dn,s),l),pow(m,2)),add(mul(2,pow(m,4)),mul(rt,add(mul(2,pow(m,3),dn),pow(m,4)),rho)),mul(4,z,pow(m,4))];
function expand(r,v,terminal){let h=hh[r+1],mid=add(K[r+1],mul(r+1,s));let p=[add(mul(r,s,mid),mul(add(div(dn,l),pow(m,2)),h),T,mul(r*r,pow(s,2)),mul(r-1,X[0])),
add(mul(2+2*r,pow(m,2),h),mul(F,rho,add(dn*h,mul(m,v[0]))),mul(r-1,X[1])),add(mul(F,terminal?z:rho,m,v[1]),mul(r-1,X[2]))];if(!terminal)p.push(mul(F,rho,m,v[2]));return p;}
const e4=[add(hh[5]*A,mul(4,s,K[5])),hh[5]*B],p=expand(2,expand(3,e4,true),false);
const bs=[add(dn*hh[2],mul(m,p[0])),...p.slice(1).map(x=>mul(m,x))],bh=add(K[2],mul(2,s)),beta=q(".0331");
less("primitive smoothing coefficient",mul(pow(q("1.146"),3),z),mul(N,pow(beta,3)));less("primitive square root","1.312",pow("1.146",2));
const coeff=[add(div(mul(bh,add(mul(m,D1),pow(m,2))),N),mul(add(div(D1,l),pow(m,2)),hh[2])),add(mul(2,bh,pow(m,2),beta),mul(2,pow(m,2),hh[2],add(rho,beta)),mul(F,rho,bs[0])),...bs.slice(1).map(x=>mul(F,rho,x))];
const nz=add(K[1],mul(2,s),div(pow(s,2),N)),res=add(mul(m,D1,nz),mul(pow(m,2),add(...coeff.map((x,i)=>div(x,i+1))))),lost=add(mul(pow(m,2),nz),mul(add(pow(m,2),mul(m,D1)),s)),w=add(mul(2,pow(m,4)),mul(2,pow(m,3),D1)),u=add(mul(4,pow(m,6)),mul(3,pow(m,5),D1));
const err=add(div(add(res,lost,w),N),div(u,N*N));less("full adverse at most .98",err,".98");less("endpoint capacity surplus",add(".98",q(1,256)),pow(l,2));
console.log(JSON.stringify({minimumOrder:String(N),upperRange:String(stop),roundedMinorNumeratorsOverOneMillion:gs.slice(1).map(x=>String(mul(x,unit)[0])),integratedAdverseUpperNumerator:String(mul(up(err),unit)[0]),denominator:"1000000",checks},null,2));
