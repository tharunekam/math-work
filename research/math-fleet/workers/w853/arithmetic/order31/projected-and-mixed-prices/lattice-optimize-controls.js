"use strict";
const assert=require("node:assert/strict");
const {optimize}=require("./lattice-optimize");
const seeds=[];
for(let s=1;s<=9;s++) {
  const d=[];
  for(let i=0;i<=8;i++)for(let j=0;j<=5;j++)d.push([i,j,1+(s*i*11+j*7+i*j)%13]);
  const N=d.reduce((sum,c)=>sum+c[2],0);
  const E=[(i,j)=>i,(i,j)=>j,(i,j)=>i*(i-1),(i,j)=>j*(j-1),(i,j)=>i*j,(i,j)=>j*(j-1)*(j-2)].map(f=>[d.reduce((sum,[i,j,w])=>sum+w*f(i,j),0),N]);
  const r=optimize([5,4],5,E),[p,q]=r.lower.map(BigInt);
  const den=4n**8n*5n**5n;
  let z=0n;
  for(const [i,j,w] of d)z+=BigInt(w)*5n**BigInt(5+i-j)*4n**BigInt(8+j-i);
  assert(p*den*BigInt(N)<=q*z);
  seeds.push({s,secant:r.secant,nodes:r.negativeNodes,lower:r.lower});
}
console.log(JSON.stringify(seeds));
