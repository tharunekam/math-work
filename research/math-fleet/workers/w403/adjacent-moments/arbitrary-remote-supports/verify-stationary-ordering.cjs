'use strict';
function audit() {
 let examined=0, lowPass=0, highPass=0, exact=[];
 const counts=[];
 for(let A=4;A<20;A++){
   const K=1n<<BigInt(A);let local=0;
   for(let m=2n;m*m<16n*K;m+=2n){
     examined++; local++;
     const n=K*(m+1n)*(m+2n), d=2n*(K+m)*(K+m+1n);
     const lower=n*K*(m+2n)>=d*(K*(m+2n)-4n);
     const upper=n*(K*m-4n)<=d*K*m;
     if(lower)lowPass++;if(upper)highPass++;
     if(lower&&upper)exact.push([A,Number(m)]);
   }
   counts.push([A,local]);
 }
 return {examined,rowsByOrderExponent:counts,pastLower:lowPass,belowUpper:highPass,survivors:exact};
}
module.exports={audit};
if(require.main===module)console.log(JSON.stringify(audit()));
