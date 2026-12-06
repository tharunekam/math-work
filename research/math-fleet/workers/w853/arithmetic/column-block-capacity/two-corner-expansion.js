"use strict";
const {minorWithOmissions}=require("./sparse-inner-minors");

function masks(h){
 return Array.from({length:1<<h},(_,m)=>Array.from({length:h},(_,i)=>i).filter(i=>m&(1<<i)));
}
function squarePermanent(A){
 const n=A.length,v=Array(1<<n).fill(0n);v[0]=1n;
 for(let m=1;m<v.length;m++){
   let i=-1;for(let u=m;u;u&=u-1)i++;
   for(let j=0;j<n;j++)if(m&(1<<j))v[m]+=A[i][j]*v[m^(1<<j)];
 }
 return v[v.length-1];
}
function canonical(n,rows,cols){
 const reverse=s=>s.map(x=>n-1-x);
 const key=(r,c)=>JSON.stringify([r.slice().sort((a,b)=>a-b),c.slice().sort((a,b)=>a-b)]);
 return [key(rows,cols),key(cols,rows),key(reverse(rows),reverse(cols)),key(reverse(cols),reverse(rows))].sort()[0];
}
function coefficients(n,tail){
 const h=tail.length;
 if(h<1||h>6||n<2*h||tail.slice().sort((a,b)=>a-b).some((v,i)=>v!==n-h+i))throw Error("terminal label permutation");
 const choices=masks(h),terms=[];
 for(const I of choices)for(const J of choices)if(I.length===J.length){
   const a=squarePermanent(I.map(i=>J.map(j=>{const d=n-1-i-j;return d<n-h?0n:BigInt(tail[d-n+h]-d);})));
   if(a)terms.push({I,J,a});
 }
 const out=new Map();
 for(const L of terms)for(const R of terms){
   const rows=L.I.concat(R.I.map(i=>n-1-i)),cols=R.J.concat(L.J.map(i=>n-1-i));
   const key=canonical(n,rows,cols);out.set(key,(out.get(key)||0n)+L.a*R.a);
 }
 return Object.fromEntries([...out.entries()].filter(([_,v])=>v!==0n).map(([k,v])=>[k,String(v)]));
}
function evaluate(n,inner,tail,cache={}){
 if(inner.length>n-tail.length)throw Error("near and terminal corrections intersect");
 const coeff=coefficients(n,tail);let sum=0n;
 for(const [key,c] of Object.entries(coeff)){
   const entry=JSON.stringify([n,inner,key]);
   if(!(entry in cache)){const [rows,cols]=JSON.parse(key);cache[entry]=String(minorWithOmissions(n,inner,rows,cols));}
   sum+=BigInt(c)*BigInt(cache[entry]);
 }
 return {permanent:String(sum),coefficientClasses:Object.keys(coeff).length};
}
module.exports={coefficients,evaluate};
