"use strict";
function sample(row,lo,hi) {
 const {j,slope,subtract}=row,ps=[5,7,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97],C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),P=2n**3328n+1n;
 if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||hi<lo||hi-lo>8e6)throw Error('invalid sample bounds');
 const n=hi-lo+1,ok=new Uint8Array(n).fill(1);
 for(const p of ps){const lx=lo%p;for(let h=0;h<p;h++){const r=(13313%p+(39936%p)*h)%p;if(r && (j*r-1)%p && (slope*r-subtract)%p)continue;for(let k=(h-lx+p)%p;k<n;k+=p)ok[k]=0;}}
 const holes=[],full=[];let count=0,signature=0n,sum=0n;
 for(let k=0;k<n;k++){if(!ok[k])continue;const z=BigInt(lo+k),r=13313n+39936n*z;signature^=z;sum=BigInt.asUintN(64,sum+z);count++;
  if(P%r===0n)holes.push(String(z));if(C%r===0n)full.push(String(z));
 }
 return {firstK:lo,lastK:hi,parameters:n,candidates:count,xor:String(signature),sumMod64:String(sum),congruenceHits:holes,divisors:full};
}
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const rows=fs.readFileSync(path.join(__dirname,"cases.txt"),"utf8").trim().split("\n").map((line,id)=>{
 const [j,slope,subtract,low,high]=line.split(/\s+/).map(Number);return {id,j,slope,subtract,low,high};
});
const size=2**20;
const result=rows.map(row=>{
 const a=row.low,b=row.high,m=Math.floor((a+b-size+1)/2);
 return {case:row.id,samples:[sample(row,a,a+size-1),sample(row,m,m+size-1),sample(row,b-size+1,b)]};
});
assert.deepEqual(result,require("./boundary-samples.json"));
console.log("Ten cases, 30 independently sieved samples,",result.flatMap(z=>z.samples).reduce((n,s)=>n+s.candidates,0),"cofactor divisions");
