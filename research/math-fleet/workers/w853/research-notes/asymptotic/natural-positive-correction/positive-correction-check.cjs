"use strict";
const Q=1000000,QQ=BigInt(Q),T=10n**15n;
function idiv(a,b){if(!Number.isSafeInteger(a)||!Number.isSafeInteger(b)||b<=0)throw Error("integer division range");let z=Math.floor(a/b);if(z*b>a)z--;if((z+1)*b<=a)z++;return z;}
function iceil(a,b){return -idiv(-a,b);}
function fl(a,b){return a>=0n?a/b:-((-a+b-1n)/b);}
function ce(a,b){return -fl(-a,b);}
function q(a,b=1){return [idiv(a*Q,b),iceil(a*Q,b)];}
const add=(a,b)=>{const v=[a[0]+b[0],a[1]+b[1]];if(!v.every(Number.isSafeInteger))throw Error("integer accumulation range");return v;},sub=(a,b)=>[a[0]-b[1],a[1]-b[0]];
const mult=(a,b)=>{const w=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [idiv(Math.min(...w),Q),iceil(Math.max(...w),Q)];};
const scale=(a,N)=>[idiv(a[0],N),iceil(a[1],N)];
function abs(a){return [a[0]<=0&&a[1]>=0?0:Math.min(Math.abs(a[0]),Math.abs(a[1])),Math.max(Math.abs(a[0]),Math.abs(a[1]))];}
function pow2(a){const w=abs(a);return mult(w,w);}
function pow3(a){return mult(a,pow2(a));}
const zero=q(0),one=q(1),two=q(2),half=q(1,2);
const H=(a,b=a)=>[BigInt(a),BigInt(b)],hMul=(a,b)=>[fl(a[0]*b[0],T),ce(a[1]*b[1],T)],hDiv=(a,b)=>[fl(a[0]*T,b[1]),ce(a[1]*T,b[0])];
function series(v){
 const v2=hMul(v,v),v2lo=v2[0],v2hi=v2[1];let a=[T,T],p=[T,T],g=[T,T],minus=[T,T],exp=[T,T];
 for(let j=1;j<=24;j++){
 const h=BigInt(j),p0=h*(2n*h+1n),num=2n*h-1n;
 a=[fl(a[0]*v2lo,T*h),ce(a[1]*v2hi,T*h)];
 p=[fl(p[0]*v2lo*num,T*p0),ce(p[1]*v2hi*num,T*p0)];
 exp=[exp[0]+a[0],exp[1]+a[1]];g=[g[0]+p[0],g[1]+p[1]];
 minus=j%2?[minus[0]-p[1],minus[1]-p[0]]:[minus[0]+p[0],minus[1]+p[1]];
 }
 if(v[0]<0n||v[1]>=T)throw Error("series endpoints");
 // For j>=25 both new/old ≤1/25. The total omitted positive terms are at most last/24.
 exp[1]+=ce(a[1],24n);g[1]+=ce(p[1],24n);minus[0]-=ce(p[1],25n);
 return {E:exp,plus:hMul(v,g),minus:hMul(v,minus)};
}
const sf=H(924138873004580n,924138873004610n);
const a=hDiv(sf,series(sf).E),s2=hMul(sf,sf);
function toI(a){return [Number(fl(a[0]*QQ,T)),Number(ce(a[1]*QQ,T))];}
function packet(N){
 if(!Number.isSafeInteger(N)||N<16||N>8192)throw Error("resolution");
 const n=BigInt(N),s=toI(sf),a0=toI(a),u=toI(s2),end=series(sf),IL=toI(hDiv(end.minus,a));
 const ILp=[IL[0]+idiv(Q*Q,2*u[1]),IL[1]+iceil(Q*Q,2*u[0])];
 const kappa=[idiv(Q*Q,ILp[1]),iceil(Q*Q,ILp[0])],coef=mult(two,sub(mult(two,u),one));
 const rows=[];
 for(let i=0;i<N;i++){
  const v=[fl(sf[0]*BigInt(i),n),ce(sf[1]*BigInt(i+1),n)],S=series(v);
  // J_- is increasing. Evaluating endpoints separately avoids cancellation across the cell.
  const lo=series([v[0],v[0]]).minus[0],hi=series([v[1],v[1]]).minus[1];
  const I=toI(hDiv([lo,hi],a)),t=toI(hMul(a,S.plus)),l=toI(hDiv([2n*v[0],2n*v[1]],hMul(a,S.E)));
  rows.push({I,t,l,d:sub(one,mult(t,l)),w:toI(hMul([2n*sf[0],2n*sf[1]],hMul(a,S.E)))});
 }
 const means=rows.map(x=>{let v=zero;for(const y of rows)v=add(v,mult(y.w,abs(sub(x.I,y.I))));return scale(v,N);});
 let grand=zero;for(let i=0;i<N;i++)grand=add(grand,mult(rows[i].w,means[i]));grand=scale(grand,N);
 function kernels(i,j,diag=false){
  const x=rows[i],y=rows[j],m=rows[Math.min(i,j)],M=rows[Math.max(i,j)];
  const Pe=add(sub(one,mult(m.d,M.l)),mult(coef,mult(x.d,y.d))),Po=mult(m.l,add(one,mult(sub(half,M.t),M.l)));
  const Qe=add(sub(sub(diag?zero:abs(sub(x.I,y.I)),means[i]),means[j]),grand),Qo=mult(q(-2),sub(m.I,mult(kappa,mult(x.I,y.I))));
  const ee=scale(add(Pe,Qe),2),eo=scale(add(Po,Qo),2),re=scale(sub(Pe,Qe),2),ro=scale(sub(Po,Qo),2);
  return {p:Pe,es:scale(add(ee,eo),2),em:scale(sub(ee,eo),2),rs:scale(add(re,ro),2),rm:scale(sub(re,ro),2)};
 }
 const di=rows.map((_,i)=>kernels(i,i,true).es);let tr=zero,dg=zero,mix=zero,t2=zero,cube=zero;
 for(let i=0;i<N;i++){
  tr=add(tr,mult(rows[i].w,di[i]));dg=add(dg,mult(rows[i].w,pow2(di[i])));
  for(let j=i;j<N;j++){
   const b=kernels(i,j),w=mult(rows[i].w,rows[j].w),m=i===j?1:2;
   const e2=add(pow2(b.es),pow2(b.em)),c3=add(add(pow3(b.es),pow3(b.em)),add(pow3(b.rs),pow3(b.rm)));
   for(let h=0;h<m;h++){
    t2=add(t2,mult(w,e2));mix=add(mix,mult(w,mult(di[i],mult(b.p,di[j]))));cube=add(cube,mult(w,c3));
   }
  }
 }
 tr=scale(tr,N);dg=scale(dg,N);t2=scale(t2,2*N*N);mix=scale(mix,2*N*N);cube=scale(cube,2*N*N);
 const falling=add(t2,scale(add(pow2(tr),tr),2)),quart=mult(q(3,2),dg),cubic=mult(q(2,3),cube),net=sub(sub(sub(falling,quart),mix),cubic);
 return {unit:Q,N,falling,quart,mix,cubic,firstCoefficient:net};
}
if(typeof module!=="undefined")module.exports={packet};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(packet(Number(process.argv[2])||512),null,2));
