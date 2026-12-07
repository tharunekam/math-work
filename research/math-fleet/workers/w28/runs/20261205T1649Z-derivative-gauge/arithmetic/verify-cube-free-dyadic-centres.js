"use strict";
// Exact finite binary-cylinder controls for the explicit irrational corollary.
function ok(v){if(!v)throw Error("check failed")}
function digit(n){let p=0;while(n){p^=n&1;n>>=1}return p}
function order(d){if(d===1)return 1;let s=2%d,r=1;while(s!==1){s=s*2%d;r++}return r}
const bits=Array.from({length:900},(_,i)=>digit(i));
let cells=0,cubeCells=0,overlapCells=0,endpointTests=0,repunitOrders=0,maxOrder=0;
for(let d=1;d<128;d+=2){
 const r=order(d);maxOrder=Math.max(r,maxOrder);
 for(let k=0;k<80;k++){
  for(const [isCube,N] of [[true,3*r],[false,2*r+1]]){
   let lo=0n;for(let i=0;i<N;i++)lo=2n*lo+BigInt(bits[k+i]);
   const den=2n**BigInt(N),first=BigInt(d)*lo,last=BigInt(d)*(lo+1n);
   const left=first/den,right=left+1n;
   // The scaled closed dyadic cell lies strictly between successive integers.
   ok(first-left*den>=1n&&right*den-last>=1n);
   ok(lo*8n>=den&&(lo+1n)*8n<=7n*den);endpointTests+=2;
   cells++;if(isCube)cubeCells++;else overlapCells++;
  }
 }
}
for(let h=2;h<=16;h++){ok(order(2**h-1)===h);repunitOrders++}
console.log(JSON.stringify({cells,cubeCells,overlapCells,endpointTests,repunitOrders,maxOrder,result:"pass"}));
