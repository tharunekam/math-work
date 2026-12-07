'use strict';
const assert=require('node:assert/strict');
function gcd(a,b){a=a<0n?-a:a;while(b){const t=a%b;a=b;b=t}return a}
function F(a,b=1n){if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]}
const plus=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>plus(a,F(-b[0],b[1]));
const times=(a,b)=>F(a[0]*b[0],a[1]*b[1]),over=(a,b)=>F(a[0]*b[1],a[1]*b[0]),sc=(a,m)=>times(a,F(BigInt(m)));
const one=F(1n),two=F(2n);
function logBounds(x){
 const t=over(sub(x,one),plus(x,one)),t2=times(t,t);let p=t,sum=F(0n);
 for(let k=0;k<32;k++){sum=plus(sum,over(sc(p,2),F(BigInt(2*k+1))));p=times(p,t2)}
 return [sum,plus(sum,over(sc(p,2),times(F(65n),sub(one,t2))))];
}
function rounded(x,upper=false){return String((x[0]*1000000000000n+(upper?x[1]-1n:0n))/x[1])}
const c=F(30n,43n),k0=F(40n,59n),w=F(9n,100n),wc=sub(one,w);
const V=plus(sub(one,c),times(w,sub(c,k0))),Z=over(plus(sub(one,times(c,c)),times(w,sub(times(c,c),times(k0,k0)))),two);
function J(x,d){return times(x,sub(sub(sub(sc(x,4),two),sc(d,2)),over(times(d,d),two)))}
function B(x,d){return plus(plus(sub(over(times(x,x),two),x),F(3n,8n)),over(d,F(4n)))}
const L=logBounds(two),A=logBounds(sc(c,2)),K=logBounds(sc(k0,2)),U=over(sub(sc(Z,2),V),sub(one,Z)),U2=times(sub(sc(Z,2),V),Z);
function latent(i){return plus(plus(sub(U,one),L[i]),plus(times(wc,J(c,A[1-i])),times(w,J(k0,K[1-i]))))}
function kl(i){return plus(sub(U2,B(one,L[1-i])),sc(plus(times(wc,B(c,A[i])),times(w,B(k0,K[i]))),2))}
const M=50n*43n*59n,ci=30n*M/43n,ki=40n*M/59n;
const grid=[ki,ci,M,...Array.from({length:16},(_,i)=>BigInt(34+i)*M/50n)].sort((a,b)=>a<b?-1:a>b?1:0);
const cells=grid.slice(0,-1).map((a,i)=>({lo:a,hi:grid[i+1],w:(grid[i+1]-a)*(a<ci?9n:100n)}));
const extra=[];
for(let j=3;j<=6;j++){
 const Mj=M**BigInt(j);let num=0n;
 function rec(depth,p,wgt){
  if(2n*p<=M**BigInt(depth))return;
  if(depth===j-2){
   for(const pen of cells){const pp=2n*p*pen.lo;
    const mass=cells.reduce((z,t)=>z+(pp*t.lo>Mj?t.w:0n),0n);
    num+=wgt*pen.w*mass*p*(M-pen.hi);
   }return;
  }
  for(const t of cells)rec(depth+1,p*t.lo,wgt*t.w);
 }
 rec(0,1n,1n);
 extra.push(F(num,(100n*M)**BigInt(j)*M**BigInt(j-1)));
}
const total=extra.reduce(plus,kl(0));
assert(BigInt(rounded(latent(0)))>=25453932097n);
assert(BigInt(rounded(kl(0)))>=14061913983n);
assert(BigInt(rounded(total))>=16729560664n);
const ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47];
const counts=[64n,128n,256n,512n].map(n=>({n,raw3:0n,toHalf3:0n,raw5:0n,toHalf5:0n,to25:0n}));
function hit(a,b,c,d,n,p,q){return a*d>b*c && (a*d-b*c)*n*q<=b*d*p}
for(let m=0;m<1<<ps.length;m++){
 let a=1n,b=1n,wgt=1n;
 for(let i=0;i<ps.length;i++){const p=BigInt(ps[i]);if((m>>i)&1){a*=p-1n;b*=p}else wgt*=p-1n}
 for(const v of counts){
  if(hit(a,b,3n,4n,v.n,1n,1n))v.raw3+=wgt;
  if((m&2)&&hit(a,b,1n,2n,v.n,2n,3n))v.toHalf3+=wgt;
  if(hit(a,b,5n,8n,v.n,1n,1n))v.raw5+=wgt;
  if((m&4)&&hit(a,b,1n,2n,v.n,4n,5n))v.toHalf5+=wgt;
  if(!(m&4)&&hit(a,b,25n,32n,v.n,5n,4n))v.to25+=wgt;
 }
}
for(const v of counts){assert.equal(v.raw3,2n*v.toHalf3);assert.equal(4n*v.raw5,16n*v.toHalf5+v.to25)}
console.log(JSON.stringify({denominator:'1000000000000',latentBounds:[rounded(latent(0)),rounded(latent(1),true)],twoRankKLBds:[rounded(kl(0)),rounded(kl(1),true)],additionalKLGridLower:extra.map(q=>rounded(q)),resultingKLLower:rounded(total),verifiedRightTransferScales:counts.map(v=>Number(v.n)),allMasks:1<<ps.length},null,2));
