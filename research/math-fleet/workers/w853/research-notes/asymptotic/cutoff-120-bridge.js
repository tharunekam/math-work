"use strict";
function gcd(x,y){ x=x<0n?-x:x; while(y){const r=x%y;x=y;y=r;} return x; }
function q(x,y=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);if(y<0n){x=-x;y=-y;} const g=gcd(x,y);return [x/g,y/g];}
function add(a,b){a=q(a);b=q(b);return q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function mul(...xs){return xs.map(x=>q(x)).reduce((a,b)=>q(a[0]*b[0],a[1]*b[1]),q(1));}
function div(a,b){b=q(b);return mul(a,q(b[1],b[0]));}
function sub(a,b){return add(a,mul(-1,b));}
function le(a,b){return sub(a,b)[0]<=0n;}
function power(a,k){a=q(a);return q(a[0]**BigInt(k),a[1]**BigInt(k));}
function sqrtup(a){a=q(a);const base=1000000000n;let l=0n,h=base;
 while(h*h*a[1]<a[0]*base*base)h*=2n;
 while(h-l>1n){const y=(l+h)/2n;if(y*y*a[1]<a[0]*base*base)l=y;else h=y;}return q(h,base);}
function decimal(a){a=q(a);return Number((a[0]*1000000000n+a[1]-1n)/a[1])/1e9;}

const unit=10000000n;
function up(x){x=q(x);return q((x[0]*unit+x[1]-1n)/x[1],unit);}
function down(x){x=q(x);return q(x[0]*unit/x[1],unit);}
function max(...xs){return xs.map(x=>q(x)).reduce((a,b)=>le(a,b)?b:a);}

function min(a,b){return le(a,b)?a:b;}
function cubeUpper(x){const k=1000000000n;let lo=0n,hi=k;while(hi**3n*x[1]<x[0]*k**3n)hi*=2n;
 while(hi-lo>1n){const m=(lo+hi)/2n;if(m**3n*x[1]<x[0]*k**3n)lo=m;else hi=m;}return q(hi,k);}
const small=require("./cutoff-120-small"),medium=require("./cutoff-120-medium");
function expLow(x,n){let term=q(1),sum=q(1);for(let k=1;k<=n;k++){term=div(mul(term,x),k);sum=add(sum,term);}return sum;}
function base(n,u,r){
 const d=[q(1)],sigma=q(31120,100000),fourth=q(6526,100000),lam=q(501,1000),F=[q(1)],f=[q(1)];
 for(let j=1;2*j<=r;j++){
  let v=mul(sigma,d[j-1]);for(let t=2;t<=j;t++)v=add(v,mul(fourth,power(lam,2*t-4),d[j-t]));d[j]=div(v,2*j);
  F[j]=mul(F[j-1],q(n*n,(n-2*j+1)*(n-2*j+2)));f[j]=mul(f[j-1],q(u*u,(u-2*j+1)*(u-2*j+2)));
 }
 const k=r+1,L=q(562,1000),tail=up(div(mul(q(272,100),q(219,100),sqrtup(q(k)),power(L,k)),sub(1,mul(L,sqrtup(q(k+1,k))))));
 return {d,F,f,tail};
}
function verify(){
 const n=120,u=124,geometry=q(183964052,1000000000),H=q(1191,1000),s=q(1238,1000),cutoffs=[20,18,22],tables=cutoffs.map(r=>base(n,u,r));
 let worst=q(2),where=0,count=0;const used={};
 for(let i=750;i<2400;){
  const hi=Math.min(i+10,2400),a=q(i,100000),b=q(hi,100000),all=small.onCircle(a,b,24,true);
  let best=q(0),selected=null;
  for(const [h,r] of cutoffs.entries()){
   const y=medium.cell(n,r,geometry,a,b),t=tables[h];let delta=q(0),loss=add(t.tail,y.tail);
   for(let j=1;2*j<=r;j++){
    const d=sub(y.dd[j],t.d[j]);delta=add(delta,mul(le(0,d)?t.f[j]:t.F[j],d));
   }
   for(let k=3;k<=r;k++)loss=add(loss,all[k]);
   const ratio=sub(1,div(max(0,sub(loss,delta)),H));const value=mul(ratio,expLow(mul(a,sub(s,q(1,256))),6));
   if(le(best,value)){best=value;selected=r;}if(le(q(10000001,10000000),best))break;
  }
  if(!le(q(10000001,10000000),best))throw Error("anchored comparison "+i+" upper target below 1: "+decimal(best));
  used[selected]=(used[selected]||0)+1;if(le(best,worst)){worst=best;where=i;}count++;i=hi;
 }
 return {orders:[n,u],displacement:[".0075",".024"],cells:count,cutoffsUsed:used,leastAdjustedRatio:decimal(worst),worstLeft:where+"/100000"};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(),null,2));
