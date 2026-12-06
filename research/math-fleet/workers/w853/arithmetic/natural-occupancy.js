"use strict";
const {allMinors}=require("./natural-adjoint");
function gate(n) {
 const {C,P}=allMinors(n);
 const counts=Array(n).fill(0n);
 for(let d=1;d<n;d++)for(let i=0;i+d<n;i++)counts[d]+=2n*BigInt(d)*C[i][i+d];
 if(counts.reduce((a,b)=>a+b,0n)!==BigInt(n)*P)throw Error("edge occupancy sum");
 let tail=n-1;
 while(tail>1&&counts[tail-1]>counts[tail])tail--;
 let other=0,strict=0;
 for(let d=1;d<n;d++)for(let e=d+1;e<n;e++)if(counts[d]>counts[e]){
   strict++;if(d+e<n)other++;
 }
 return {n,naturalPermanent:String(P),occupancyNumerators:counts.slice(1).map(String),strictTailStart:tail,
   strictlyCertifiedTranspositions:strict,newBeyondReflection:other};
}
module.exports={gate};
if(require.main===module){const rows=[];for(let n=Number(process.argv[2]);n<=Number(process.argv[3]);n++)rows.push(gate(n));console.log(JSON.stringify(rows,null,2));}
