'use strict';
const assert=require('node:assert/strict');
const {grade}=require('./quadratic-pin-incidence.js');
function field(h){
 const table={1:[-1,1],2:[1,1],4:[1,0,1],5:[1,1,1,1,1],6:[1,-1,1],7:[1,1,1,1,1,1,1],24:[1,0,0,0,-1,0,0,0,1],12:[1,0,-1,0,1],18:[1,0,0,-1,0,0,1]};
 const phi=table[h].map(BigInt),d=phi.length-1,gg=(a,b)=>b?gg(b,a%b):a<0n?-a:a;
 function make(v,n=1n){
  assert(n!==0n);v=v.slice();
  for(let j=v.length-1;j>=d;j--){const t=v[j];if(t)for(let i=0;i<d;i++)v[j-d+i]-=t*phi[i];}
  v=v.slice(0,d);while(v.length<d)v.push(0n);
  const g=v.reduce(gg,n)*(n<0n?-1n:1n);const a=v.map(t=>t/g),b=n/g;
  return {a,b,toJSON(){return a.join(',')+'/'+b;}};
 }
 const F=(a,b=0,n=1)=>make([BigInt(a),BigInt(b)],BigInt(n));
 const add=(x,y)=>make(x.a.map((a,i)=>a*y.b+y.a[i]*x.b),x.b*y.b);
 const sub=(x,y)=>make(x.a.map((a,i)=>a*y.b-y.a[i]*x.b),x.b*y.b);
 const mul=(x,y)=>{let z=Array(2*d-1).fill(0n);x.a.forEach((a,i)=>y.a.forEach((b,j)=>{z[i+j]+=a*b;}));return make(z,x.b*y.b);};
 const zero=x=>x.a.every(a=>!a),one=F(1),w=F(0,1),pw=[one],cache=new Map();
 for(let i=1;i<h;i++)pw.push(mul(pw.at(-1),w));
 const units=Array.from({length:h-2},(_,i)=>i+2).filter(k=>gg(BigInt(k),BigInt(h))===1n);
 function conjugate(x,k){
  const ret=Array(d).fill(0n);x.a.forEach((a,j)=>pw[j*k%h].a.forEach((b,i)=>{ret[i]+=a*b;}));
  return make(ret,x.b);
 }
 function inverse(x){
  assert(!zero(x));const k=x.toJSON();if(cache.has(k))return cache.get(k);
  let t=one;for(const k of units)t=mul(t,conjugate(x,k));
  const N=mul(t,x);assert(N.a.slice(1).every(a=>!a)&&N.a[0]);
  const y=make(t.a.map(a=>a*N.b),t.b*N.a[0]);assert(zero(sub(mul(y,x),one)));cache.set(k,y);return y;
 }
 const specialize=(x,w,p,mod,inv)=>{let y=0;for(const a of x.a.slice().reverse())y=mod(y*w+Number(a%BigInt(p)));return mod(y*inv(Number(x.b%BigInt(p))));};
 return {h,F,fromCoefficients:make,add,sub,mul,div:(a,b)=>mul(a,inverse(b)),zero,specialize};
}
function check(models,data){return data.map(r=>{const m=r.model,M=models[m];return grade(m,M.pins.map(x=>x[1]),r,field(M.torsion));});}
module.exports={field,check};
if(require.main===module){const fs=require('node:fs');console.log(JSON.stringify(check(JSON.parse(fs.readFileSync('../center-four-rim/low-angular-models.json')),JSON.parse(fs.readFileSync('fixed-bank-initial.json')))));}
