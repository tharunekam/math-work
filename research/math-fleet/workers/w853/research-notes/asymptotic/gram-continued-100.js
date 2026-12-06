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
// Dimension N is a common lower dimension for every estimate below.
function smooth(N,z,m,e){const separate=up(add(mul(q(535,100),z,sqrtup(q(1,N))),mul(2,m,e,sqrtup(add(mul(q(221,1000),z,power(cubeUpper(div(z,N)),2)),div(z,mul(6,N,N)))))));
 const prefix=add(mul(q(221,1000),z,power(cubeUpper(div(z,N)),2)),div(z,mul(6,N,N)));
 const gram=sqrtup(add(mul(34,prefix),div(mul(50,power(z,2)),N)));return min(separate,gram);}
function continued(N,z,lo,hi,m,e,variation,gradient,fourth,rowSquare,entry,evenOp,steps=64){
 const C=mul(m,add(variation,e)),p=sub(hi,1),h=sub(1,lo);
 if(!le(0,h)||!le(h,p))throw Error('raw endpoints');
 const raw=min(smooth(N,z,m,e),sqrtup(mul(div(z,2),add(mul(C,add(p,h)),mul(power(m,2),sub(p,h))))));
 const u0=cubeUpper(div(z,N));
 const basicH=up(add(add(rowSquare,div(mul(2,m,gradient,max(1,sub(mul(2,entry),1)),z),N)),add(mul(4,m,e,max(0,sub(entry,1)),q(656,1000),power(u0,2)),div(mul(2,power(m,4),z),N))));
 const rawBound=le(z,q(145,1000))?q(445,1000):le(z,q(180,1000))?q(465,1000):le(z,q(350,1000))?q(540,1000):q(620,1000);
 const H=min(basicH,rawBound);
 const op=up(add(evenOp,sqrtup(div(mul(q(25550,1000),z),N)))), row=up(div(sqrtup(div(H,N)),lo));
 let nl=q(0),vl=q(1),vh=q(1),allLow=q(1),allHigh=q(1);
 for(let j=1;j<=steps;j++){
  const u=q(j,steps);let stepLow=down(sub(vl,q(1,20))),stepHigh=up(add(vh,q(1,20))),next=null;
  for(let it=0;it<4;it++){
   const k=up(div(mul(power(stepHigh,2),op),lo));
   if(!le(q(1,1000),stepLow))return null;
   const rawOverlap=div(mul(power(q(10836,10000),2),sub(1,q(4,BigInt(N)*BigInt(N)))),mul(8,hi));
   const gap=max(sub(1,k),mul(rawOverlap,div(stepLow,stepHigh)));
   const nd=up(add(nl,div(mul(stepHigh,raw),mul(steps,lo,gap))));
   const t=max(sub(1,stepLow),sub(stepHigh,1)),plus=up(add(mul(t,C,z),div(mul(hi,power(nd,2)),2))),minus=up(add(plus,div(mul(u,power(m,2),z),2))),err=up(mul(row,nd));
   const lowDen=sub(sub(1,div(minus,N)),err);if(!le(q(1,100),lowDen))return null;
   const newLo=down(div(add(1,mul(u,sub(div(1,hi),1))),add(add(1,div(plus,N)),err)));
   const newHi=up(div(add(1,mul(u,sub(div(1,lo),1))),lowDen));
   if(it===0&&(le(newLo,stepLow)||le(stepHigh,newHi)))return null;
   stepLow=max(stepLow,newLo);stepHigh=min(stepHigh,newHi);next=nd;
  }
  nl=next;vl=stepLow;vh=stepHigh;allLow=min(allLow,vl);allHigh=max(allHigh,vh);
 }
 return {vmin:allLow,vmax:allHigh,square:up(power(nl,2)),rawRow:H};
}
module.exports={continued};