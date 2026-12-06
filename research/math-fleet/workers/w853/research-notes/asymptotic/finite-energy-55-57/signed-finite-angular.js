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

// All computations use a verified upper bound rounded to 30 decimal places.
function computeTail(N,r,eta,xi,F2,leading,traceNorm,negativeOp){
  const data=require("./centered-esp-by-degree-21-169.json").rows.find(v=>v.n===N);
  if(!data||data.squaredMillionths.length!==N+1)throw Error("degree table");
  const W=10n**24n,ceil=(x,y)=>(x+y-1n)/y,mup=(x,y)=>ceil(x*y,W),mlo=(x,y)=>x*y/W;
  const convert=(x,upward=true)=>{x=q(x);if(x[0]<0n||x[1]<=0n)throw Error("nonnegative bound");return upward?ceil(x[0]*W,x[1]):x[0]*W/x[1];};
  const remainder=max(0,sub(F2,power(leading,2))),tau=max(0,div(sub(traceNorm,1),2)),negative=min(negativeOp,eta);
  const h1=convert(traceNorm),hi=convert(eta),sep=convert(min(eta,xi)),rem=convert(remainder),tn=convert(tau),ep=convert(negative),sq=convert(min(remainder,mul(tau,negative)));
  const low=convert(leading,false),marks=[W,3n*W/2n,2n*W,3n*W];
  function vector(mark,allRest){
    const markedTrace=allRest?h1-low:tn,markedSq=allRest?rem:sq,markedOp=allRest?sep:ep;
    const moment=[0n,h1+mup(mark-W,markedTrace)],out=[W];
    let a=W,b=W,e=W,m=W;
    for(let j=1;j<=N;j++){
      a=mup(a,hi);m=mup(m,mark);
      if(j>=2){moment[j]=a+mup(rem,b)+mup(mup(m-W,markedSq),e);b=mup(b,sep);e=mup(e,markedOp);}
    }
    for(let j=1;j<=N;j++){let s=0n;for(let k=1;k<=j;k++)s+=moment[k]*out[j-k];out[j]=ceil(s,BigInt(j)*W);}
    return out;
  }
  const unmarked=vector(W,false),negativeMarked=marks.slice(1).map(m=>vector(m,false)),restMarked=marks.slice(1).map(m=>vector(m,true));
  let total=0n;
  for(let k=r+1;k<=N;k++){
    let bound=unmarked[k];
    for(let t=1;t<marks.length;t++){
      const rest=ceil(restMarked[t-1][k]*W,marks[t]);if(rest<bound)bound=rest;
      if(k%2===0){const nv=ceil(negativeMarked[t-1][k]*W,marks[t]);if(nv<bound)bound=nv;}
    }
    total+=ceil(BigInt(data.squaredMillionths[k])*bound,1000000n);
  }
  return up(q(total,W));
}
module.exports={computeTail};
