"use strict";
function bandRookCoefficients(bands,marked) {
  const n=bands.length,lim=2**n,ranks=new Uint8Array(lim),idx=new Uint8Array(lim),dp=Array(lim),a=bands.map(BigInt);
  for(let d=0;d<n;d++)idx[1<<d]=d;
  dp[0]=[1n];
  for(let m=1;m<lim;m++){
    const k=ranks[m]=ranks[m&(m-1)]+1, p=Array(k+1).fill(0n),i=k-1;
    for(let t=m;t;t&=t-1){const z=t&-t,j=idx[z],d=Math.abs(i-j),q=dp[m^z],w=a[d];
      if(w!==0n)for(let r=0;r<k;r++)p[r]+=w*q[r];
      if(d===marked)for(let r=0;r<k;r++)p[r+1]+=q[r];
    }
    dp[m]=p;
  }
  return dp[lim-1];
}
function compare(n,d,e){
  const b=Array.from({length:n},(_,i)=>i);b[e]=b[d];
  const left=bandRookCoefficients(b,d),right=bandRookCoefficients(b,e);
  return left.map((v,i)=>v-right[i]);
}
module.exports={bandRookCoefficients,compare};