"use strict";
const fs=require('node:fs'),path=require('node:path');
const [input,out]=process.argv.slice(2);
const rows=JSON.parse(fs.readFileSync(input)),all=new Map(), witnesses=[];
const seenPrimes=new Set([23n,137n,547n]);
let nEdge=0,nPrice=0,nSpecial=0,nPower=0,maxSubset=0,cases=0;
for(const row of rows){
 const needed=new Set(), {state}=row, X=state.X.map(BigInt), b=BigInt(state.b),z=BigInt(row.z),H=BigInt(row.H),e=BigInt(row.e),M=BigInt(row.scale);
 const D=BigInt(state.D),w=row.a.map(BigInt),childMap=new Map(row.children.map(k=>{const a=k.split('/');return [a[1],{l:a[0],D:a[2],X:a.slice(3)}]}));const used=new Set();
 const add=(n,t)=>{needed.add(String(n));all.set(String(n),t)};
 for(let k=0n;k<e;k++){const n=2n**k-1n;if(n>=z&&!seenPrimes.has(n)){nPower++;add(n,'mersenne')}}
 function visit(j,p,paid,mask){
  if(j<X.length){
   visit(j+1,p,paid,mask);visit(j+1,p*X[j],paid+w[j],mask|(1<<j));return;
  }
  const h=(z-1n>H?z-1n:H),lo=b+1n<z?b+1n:z,special=6n*p-1n;
  if(lo<=special&&special<=h&&special%2097152n===1n){nSpecial++;add(special,'special')}
  for(let k=1n,n=2n*p-1n;n<=h;n=2n*n+1n,k++){
   if(n>=z&&n<=H&&mask&&2n*M>paid*(n-1n)){nPrice++;add(n,'price')}
   if(n>b&&n<z&&!seenPrimes.has(n)){
    nEdge++;const child=childMap.get(String(n));
    if(child){
     const xs=X.filter((_,i)=>!(mask>>i&1)).concat(n).map(String).sort();
     if(child.l!==String(BigInt(state.l)-1n)||child.D!==String(D<<k)||xs.join()!==child.X.map(String).sort().join())throw Error('child tuple mismatch');
     used.add(String(n));
    }else add(n,'edge');
   }
  }
 }
 if(X.length>20)throw Error('expanded subset outside plan');maxSubset=Math.max(maxSubset,1<<X.length);visit(0,1n,0n,0);cases+=1<<X.length;
 if(used.size!==childMap.size)throw Error("a successor was not reproduced");
 witnesses.push({state,needs:[...needed]});
}
fs.writeFileSync(out,JSON.stringify({witnesses,needs:[...all.keys()],maximum_subsets:maxSubset,subsets:cases,composite_demand:{prime_edges:nEdge,underpaid_prices:nPrice,special:nSpecial,mersenne:nPower}}));
console.log(JSON.stringify({rows:rows.length,distinct:all.size,maxSubset,subsets:cases,nEdge,nPrice,nPower,nSpecial}));
