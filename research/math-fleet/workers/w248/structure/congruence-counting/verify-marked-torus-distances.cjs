'use strict';
const {markedTorusDistances}=require('./marked-projective-torus-distances.cjs');
function check(n,cap,A,B){
 const m=x=>(x%n+n)%n,mul=([a,b,c,d],[e,f,g,h])=>[m(a*e+b*g),m(a*f+b*h),m(c*e+d*g),m(c*f+d*h)];
 function key(M){const p=M.join(),q=M.map(v=>m(-v)).join();return p<q?p:q;}
 const I=[1,0,0,1],S=[0,n-1,1,0],T=[1,1,0,1],V=[1,n-1,0,1],dist=new Map([[key(I),0]]);
 let front=[I];for(let i=1;i<=cap;i++){const next=[];for(const x of front)for(const g of [S,T,V]){const y=mul(x,g),k=key(y);if(dist.has(k))continue;dist.set(k,i);next.push(y);}front=next;}
 const z=markedTorusDistances(n,cap,A,B);for(const [u,d,a] of z.rows){let v=1;while(v*u%n!==1)v++;
  const H=[u,0,0,v],D=mul(mul(A,H),B),E=mul(mul(A,mul(S,H)),B);
  if((dist.get(key(D))??null)!==d||(dist.get(key(E))??null)!==a)throw Error('marked distance '+[n,cap,u,d,a]);
 }return [n,cap,z.rows.length,z.equalTests,z.swapTests,dist.size];
}
function verify(){
 const A=[2,1,1,1],B=[1,3,0,1],I=[1,0,0,1],S=[0,-1,1,0];
 return [[6,5,A,B],[9,7,A,S],[12,8,I,B],[15,10,B,A],[17,9,A,B],[18,10,S,A],[21,9,I,I],[24,12,A,B],[30,11,B,B],[31,12,I,A],[36,13,A,A],[40,14,A,B]].map(t=>check(...t));
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={check,verify};
