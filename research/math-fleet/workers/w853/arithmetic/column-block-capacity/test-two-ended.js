"use strict";
const {exact}=require("./two-ended-permanent");
function direct(f){
 const n=f.length,dp=Array(1<<n).fill(0n);dp[0]=1n;
 for(let mask=1;mask<(1<<n);mask++){
   let r=-1;for(let u=mask;u;u&=u-1)r++;
   for(let j=0;j<n;j++)if(mask&(1<<j))dp[mask]+=dp[mask^(1<<j)]*BigInt(f[Math.abs(r-j)]);
 }
 return dp[dp.length-1];
}
function run(){
 let all=0,extra=0,x=72521;
 for(let n=2;n<=7;n++){
   const f=Array.from({length:n},(_,i)=>i);
   function visit(j){if(j===n){if(exact(n,f).permanent!==String(direct(f)))throw Error(JSON.stringify(f));all++;return;}
   for(let a=j;a<n;a++){[f[j],f[a]]=[f[a],f[j]];visit(j+1);[f[j],f[a]]=[f[a],f[j]];}}visit(1);
 }
 for(let n=8;n<=13;n++)for(let k=0;k<10;k++){
   const f=Array.from({length:n},(_,i)=>i),sites=[1,2,n-3,n-2,n-1];
   for(let a=sites.length-1;a>0;a--){x=(Math.imul(x,1664525)+1013904223)>>>0;let b=x%(a+1);[f[sites[a]],f[sites[b]]]=[f[sites[b]],f[sites[a]]];}
   if(exact(n,f).permanent!==String(direct(f)))throw Error(JSON.stringify(f));extra++;
 }
 return {completeSmallLabelings:all,mixedEndpointLabelings:extra,largestIndependentOrder:13,originalRootVerdict:null};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run()));
