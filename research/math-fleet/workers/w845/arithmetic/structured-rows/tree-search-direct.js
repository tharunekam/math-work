'use strict';
// Multiply the known coefficient prefixes as integer polynomials. At degree n
// each newly chosen sign occurs only alone, with all other factors constant.
function direct(factors,N) {
 const f=factors.filter(([w,len])=>w<=N&&len>1),a=f.map(([w,len])=>[1,...Array(Math.min(len-1,Math.floor(N/w))).fill(0)]);
 const counts=Array(N+1).fill(0);let nodes=0;
 function go(n){
  if(n>N)return;nodes++;
  const free=[],p=Array(n+1).fill(0);p[0]=1;
  for(let i=0;i<f.length;i++){
   const [w,len]=f[i];
   if(n%w===0&&n/w<len){a[i][n/w]=0;free.push([i,n/w]);}
   for(let s=n;s>=w;s--){for(let k=1;k<len&&k*w<=s&&k*w<n;k++)p[s]+=a[i][k]*p[s-k*w];}
  }
  for(let mask=0;mask<2**free.length;mask++){
   let c=p[n];for(let j=0;j<free.length;j++){const [i,k]=free[j],v=1-2*((mask>>j)&1);a[i][k]=v;c+=v;}
   if(Math.abs(c)>1||(n===1&&c<0))continue;counts[n]++;go(n+1);
  }
 }
 go(1);return {nodes,counts};
}
module.exports={direct};