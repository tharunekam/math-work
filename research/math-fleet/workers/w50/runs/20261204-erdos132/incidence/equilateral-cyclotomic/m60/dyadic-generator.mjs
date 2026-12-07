// Exact arithmetic with power-basis coordinates over Z[z]/Phi_60(z).
import assert from "node:assert/strict";

const degree = 16;
const phi = [1,0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0,1];
const zero = () => Array(degree).fill(0n);
const constant = n => { const a=zero(); a[0]=BigInt(n); return a; };
const add = (a,b) => a.map((x,i)=>x+b[i]);
const scale = (a,c) => a.map(x=>x*BigInt(c));
const mul = (a,b) => {
  const c=Array(2*degree-1).fill(0n);
  for (let i=0;i<degree;i++)
    for (let j=0;j<degree;j++) c[i+j]+=a[i]*b[j];
  for (let i=c.length-1;i>=degree;i--)
    for (let j=0;j<degree;j++) c[i-degree+j]-=BigInt(phi[j])*c[i];
  return c.slice(0,degree);
};
const pow = (a,n) => {
  let b=constant(1);
  for (;n;n=Math.floor(n/2)) {
    if (n%2) b=mul(b,a);
    a=mul(a,a);
  }
  return b;
};
const z=zero();
z[1]=1n;
const unit=constant(1);
const root = n => pow(z,(n%60+60)%60);
const conjugate = a => a.reduce((b,x,i)=>add(b,scale(root(-i),x)),zero());
const i=root(15);
const sqrt3=add(root(5),root(-5));
const sqrt5=add(unit,scale(add(root(12),root(-12)),2));
assert.deepEqual(pow(i,2),constant(-1));
assert.deepEqual(pow(sqrt3,2),constant(3));
assert.deepEqual(pow(sqrt5,2),constant(5));
const s=mul(i,mul(sqrt3,sqrt5));
const fourG=mul(add(unit,i),add(sqrt5,mul(i,sqrt3)));
assert.deepEqual(pow(fourG,2),scale(mul(i,add(unit,s)),4));
assert.deepEqual(mul(fourG,conjugate(fourG)),constant(16));
const poly=add(add(scale(pow(fourG,8),4),scale(pow(fourG,4),-7*4**4)),constant(4*4**8));
assert.deepEqual(poly,zero());
const json = a => a.map(Number);
console.log(JSON.stringify({
  cyclotomic_order:60,
  phi_low_to_high:phi,
  four_g:json(fourG),
  four_g_conjugate:json(conjugate(fourG)),
  four_g_squared:json(pow(fourG,2)),
  identities:["g^2 = i*(1+sqrt(-15))/4","g*conj(g)=1","4*g^8-7*g^4+4=0"],
},null,2));
