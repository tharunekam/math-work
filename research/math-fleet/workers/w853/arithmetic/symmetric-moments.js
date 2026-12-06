"use strict";

// The reflection of column j is n-1-j. Reversing the rows of a Toeplitz
// distance matrix is exactly the same operation as reversing its columns.
function symmetricMoments(bands) {
  const n=bands.length;
  if(n<2 || n>24 || bands.some(v=>!Number.isSafeInteger(v)||v<0)) throw Error("invalid reference bands");
  const h=Math.floor(n/2),lim=2**n,full=lim-1;
  const b=bands.map(BigInt),rank=new Uint8Array(lim),idx=new Uint8Array(lim),reverse=new Uint32Array(lim);
  for(let c=0;c<n;c++)idx[2**c]=c;
  for(let s=1;s<lim;s++){
    const e=s&-s,t=s^e;rank[s]=rank[t]+1;reverse[s]=reverse[t]|(1<<(n-1-idx[e]));
  }
  const dp=Array(lim),adj=Array(lim),grad=Array(n).fill(0n);
  dp[0]=1n;
  for(let s=1;s<lim;s++){
    const k=rank[s];if(k>h)continue;
    const i=k-1;let sum=0n;
    for(let t=s;t;t&=t-1){const e=t&-t,j=idx[e];sum+=b[Math.abs(i-j)]*dp[s^e];}
    dp[s]=sum;
  }
  let permanent=0n;
  for(let s=0;s<lim;s++){
    if(rank[s]!==h)continue;
    if(n%2===0){
      const partner=reverse[full^s];
      permanent+=dp[s]*dp[partner];adj[s]=2n*dp[partner];
    } else {
      let sum=0n;
      for(let t=full^s;t;t&=t-1){
        const e=t&-t,j=idx[e],partner=reverse[full^s^e],d=Math.abs(h-j);
        sum+=b[d]*dp[partner];grad[d]+=dp[s]*dp[partner];
      }
      permanent+=dp[s]*sum;adj[s]=2n*sum;
    }
  }
  for(let s=lim-1;s;s--){
    const k=rank[s];if(k>h)continue;
    const a=adj[s]||0n;if(a===0n)continue;
    const i=k-1;
    for(let t=s;t;t&=t-1){
      const e=t&-t,j=idx[e],d=Math.abs(i-j),p=s^e;
      grad[d]+=a*dp[p];adj[p]=(adj[p]||0n)+a*b[d];
    }
  }
  const counts=grad.map((x,d)=>x*b[d]);
  if(counts.reduce((u,v)=>u+v,0n)!==BigInt(n)*permanent)throw Error("Euler homogeneity");
  return {permanent,derivatives:grad,counts};
}
module.exports={symmetricMoments};