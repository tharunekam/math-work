"use strict";
const assert=require("node:assert/strict"),{maximize}=require("./exact-energy-path");
let permutations=0,projections=0,energies=0;
for(let order=3;order<=10;order++){
 const n=order-1,cost=[(i,j)=>BigInt(13*i-7*j)*(BigInt(i-j)**2n),(i,j)=>BigInt((i+3)*(j+1)%17-7),(i,j)=>BigInt(1+i*i)*(BigInt(i-j)**2n)];
 const maxima=new Map();
 function rec(i,mask,energy,sums){
  if(i>n){permutations++;if(!energy||energy>70)return;let v=maxima.get(energy);
   if(!v){v=sums.slice();maxima.set(energy,v);}else for(let k=0;k<v.length;k++)if(sums[k]>v[k])v[k]=sums[k];return;}
  for(let j=1;j<=n;j++){const bit=1<<(j-1);if(mask&bit)continue;
   rec(i+1,mask|bit,energy+(j-i)**2,sums.map((v,k)=>v+cost[k](i,j)));}
 }
 rec(1,0,0,cost.map(()=>0n));
 for(const [L,expected] of maxima){assert.deepEqual(maximize(order,L,cost).best,expected);projections+=cost.length;energies++;}
}
console.log(JSON.stringify({orders:[3,10],exhaustivePermutations:permutations,energyLayers:energies,individualMaximumChecks:projections}));
