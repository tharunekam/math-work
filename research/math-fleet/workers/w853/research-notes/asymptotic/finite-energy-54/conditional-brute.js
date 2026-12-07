"use strict";
const assert=require("node:assert/strict"),path=require("node:path");
const base=(process.argv[2]?path.resolve(process.argv[2]):__dirname),PC=require(path.join(base,"primitive-conditional")),PG=require(path.join(base,"primitive-gram"));
function* perms(a,i=0){if(i===a.length){yield a;return;}for(let j=i;j<a.length;j++){[a[i],a[j]]=[a[j],a[i]];yield*perms(a,i+1);[a[i],a[j]]=[a[j],a[i]];}}
const cert=[];for(let n=5;n<=8;n++){const g=PG.gram(n),local=Array.from({length:n},(_,i)=>BigInt(1901*i*i*(i%2?1:-1)));
 const c=require(path.join(base,"energy-costs-capacity")).pricesForVariance(n,2),j=require(path.join(base,"energy-costs-joint")).pricesForVariance(n,2),zs=new Map();let count=0;
 for(const f of perms(Array.from({length:n-1},(_,i)=>i+1))){const del=[0,...f.map((x,i)=>x-i-1)],L=del.reduce((x,y)=>x+y*y,0);if(!L||L>32)continue;
  if(!zs.has(L))zs.set(L,[1,4,16].map(p=>{const row=PC.table(n,L,g,local,p);return {row,max:row.values.map(()=>-Infinity)};}));
  const x=del.reduce((s,d,i)=>s+2*Number(local[i])*d,0);let H=0,prim=0;
  for(let i=1;i<n-1;i++){prim+=del[i];H+=Math.ceil(5*(g.diagTwice[i]*prim**2+L*g.off[i]*prim)/(6*n*n));}
  const lo=Math.floor(del.reduce((s,d,i)=>s+Number(c.w2[i])*d*d,0)/L),hi=Math.ceil(del.reduce((s,d,i)=>s+Number(c.w3[i])*d*d,0)/L);
  for(const z of zs.get(L)){const a=z.row,gm=Math.ceil(x/L),b=PC.bounds(a,lo,hi,gm);assert(!b.empty&&BigInt(H)*3n*b.b2[1]<=b.b2[0]*(5n*BigInt(n)**2n*1000000n));
   for(const [k,prof]of [Array(n).fill(0n),c.a,j.a].entries()){const score=del.reduce((s,d,i)=>s+2*Number(prof[i])*d,0);if(k)assert(L*b.gains[k-1]<=score-H);
    for(let u=0;u<a.shifts.length;u++){const t=a.shifts[u],w=t>=0?c.w3:c.w2;let v=H-score;for(let i=1;i<n;i++)v+=Math.ceil(-2*Number(local[i])*del[i]*a.penalty/4)+Math.ceil(t*Number(w[i])/4)*del[i]**2;
     const h=k*a.shifts.length+u;z.max[h]=Math.max(z.max[h],v);}}
  }count++;}
 for(const vv of zs.values())for(const v of vv)assert.deepEqual(v.max,v.row.values);
 cert.push({n,shells:zs.size,permutations:count,localPriceMaxima:315*zs.size});}
console.log(JSON.stringify(cert,null,2));
