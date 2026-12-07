'use strict';
const older=require('./first-signed-principal-relations-through-56.json').classes;
const names=["signed-principal-matrix-inventory-58-2294-2800.json","signed-principal-matrix-inventory-58-2801-3600.json","signed-principal-matrix-inventory-58-3601-5476.json"],census=names.flatMap(n=>require('./'+n).rows);
function verify(){const all=older.concat(census.map(r=>({n:r.n,length:58,basedShortestStrings:r.strings}))).sort((a,b)=>a.n-b.n);
 if(all.length!==2479||all.some((r,i)=>i&&r.n<=all[i-1].n))throw Error('level coverage');
 let total=0n,matrices=0,pairs=0,endpoints=0;const byLength={},freq={};for(const r of all)byLength[r.length]=(byLength[r.length]||0)+1;
 for(const r of census){let sum=0n,count=0,ordered=0;for(const [w,n]of Object.entries(r.distribution)){sum+=BigInt(w)*BigInt(n);count+=n;freq[w]=(freq[w]||0)+n;}
  for(const [k,n]of Object.entries(r.midpointDistribution))ordered+=Number(k)*n;
  if(sum!==BigInt(r.strings)||count!==r.integralRelators||ordered!==r.ordered)throw Error('matrix and string totals');
  total+=sum;matrices+=count;pairs+=ordered;endpoints+=r.endpoints;
 }
 if(total!==1011994126336n||matrices!==436882||pairs!==1085684||endpoints!==542386||Object.keys(freq).length!==204)throw Error('aggregate');
 return {byLength,length58:{levels:census.length,integralMatrices:matrices,strings:String(total),orderedMidpointPairs:pairs,finiteMidpointEndpoints:endpoints,stringMultiplicityClasses:Object.keys(freq).length},classes:all};
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};
