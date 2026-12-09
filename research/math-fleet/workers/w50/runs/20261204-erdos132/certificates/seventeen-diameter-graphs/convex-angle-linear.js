'use strict';

// Exact affine reduction of interior angles, in units of a straight angle.
// An odd literal denotes the supplement of the preceding even literal.
function linearAngles(symbolCount,sums,strict,parent,cone = null){
  const unit=symbolCount, cols=unit+1, basis=new Array(cols);
  const abs=x=>x<0n?-x:x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r;}return a;}
  function put(r,literal,amount){
    if(literal&1){r[unit]+=amount;r[literal>>1]-=amount;}
    else r[literal>>1]+=amount;
  }
  function reduce(r,scale=0n) {
    for(let k=0;k<cols;k++){
      const p=basis[k],a=r[k];
      if(!p||!a)continue;
      const f=gcd(a,p[k]),u=p[k]/f,v=a/f;
      let common=abs(scale*u);
      for(let j=0;j<cols;j++){
        r[j]=u*r[j]-v*p[j];
        if(common!==1n)common=gcd(common,r[j]);
      }
      scale*=u;
      if(common>1n){for(let j=0;j<cols;j++)r[j]/=common;scale/=common;}
    }
    return scale;
  }
  function add(r){
    reduce(r);
    const k=r.findIndex(x=>x!==0n);
    if(k<0)return true;
    if(k===unit)return false;
    if(r[k]<0n)for(let j=k;j<cols;j++)r[j]=-r[j];
    basis[k]=r;
    return true;
  }
  const zero=()=>Array(cols).fill(0n);
  const memo=new Set();
  for(const [a,b,c] of sums){
    const key=(Math.min(a,b)*2*unit+Math.max(a,b))*2*unit+c;
    if(memo.has(key))continue;
    memo.add(key);
    const r=zero();put(r,a,1n);put(r,b,1n);put(r,c,-1n);
    if(!add(r))return {rule:'convex-angle-linear-inconsistent'};
  }
  for(let a=0;a<2*unit;a++){
    const b=parent(a);if(a===b)continue;
    const r=zero();put(r,a,1n);put(r,b,-1n);
    if(!add(r))return {rule:'convex-angle-linear-inconsistent'};
  }
  const forms=[];
  for(let a=0;a<2*unit;a++){
    const r=zero();put(r,a,1n);const den=reduce(r,1n);
    let hi=r[unit],lo=hi;
    for(let i=0;i<unit;i++){if(r[i]>0n)hi+=r[i];else lo+=r[i];}
    if(hi<=0n||lo>=den)return {rule:'convex-angle-linear-range'};
    forms.push({r,den});
  }
  const tested=new Set();
  for(const [a,b] of strict){
    const key=a*2*unit+b;if(tested.has(key))continue;tested.add(key);
    const A=forms[a],B=forms[b];
    let hi=B.r[unit]*A.den-A.r[unit]*B.den;
    for(let i=0;i<unit;i++){
      const v=B.r[i]*A.den-A.r[i]*B.den;
      if(v>0n)hi+=v;
    }
    if(hi<=0n)return {rule:'convex-angle-linear-order'};
  }
  if(cone){
    const free=Array.from({length:cols},(_,i)=>i).filter(i=>!basis[i]);
    if(!free.includes(unit))free.push(unit);
    const rows=[];
    function constraint(vector){
      const h=vector.reduce(gcd,0n)||1n;
      const a=free.map(i=>Number(vector[i]/h));
      if(a.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>1000000000))return;
      rows.push({a,strict:true});
    }
    for(const {r,den} of forms){
      constraint(r);
      const u=r.map(x=>-x);u[unit]+=den;constraint(u);
    }
    for(const [a,b] of strict){
      const A=forms[a],B=forms[b];
      constraint(B.r.map((x,i)=>x*A.den-A.r[i]*B.den));
    }
    const verdict=cone(rows,free.length,60);
    if(verdict.feasible===false)return {rule:'convex-angle-joint-cone'};
  }
  return {classes:forms.map(({r,den})=>[den,...r].join(','))};
}
module.exports={linearAngles};
