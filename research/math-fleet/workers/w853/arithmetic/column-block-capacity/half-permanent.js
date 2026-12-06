"use strict";
function makePermanent(n){
  if(!Number.isInteger(n)||n<2||n>24)throw Error("order from 2 through 24 required");
  const N=2**n,last=N-1,h=Math.floor(n/2),kmax=n-h,base=2**42,B=BigInt(base);
  let upper=1n;for(let i=1;i<=kmax;i++)upper*=BigInt(i*(n-1));
  if(upper/B+BigInt(n*n)>=2n**53n||BigInt(kmax*(n-1))*B>=2n**53n)throw Error("unsafe limb bound");
  const rank=new Uint8Array(N),rev=new Uint32Array(N),lo=new Float64Array(N),hi=new Float64Array(N);
  for(let s=1;s<N;s++){rank[s]=rank[s&(s-1)]+1;rev[s]=(rev[s>>>1]>>>1)+(s%2)*(N/2);}
  return function permanent(f){
    if(f.length!==n||f[0]!==0||new Set(f).size!==n||!f.every(x=>Number.isInteger(x)&&x>=0&&x<n))throw Error("invalid labels");
    const rows=Array.from({length:kmax},(_,i)=>Array.from({length:n},(_,j)=>f[Math.abs(i-j)]));
    lo[0]=1;hi[0]=0;
    for(let s=1;s<N;s++){
      const k=rank[s];if(k>kmax)continue;
      const row=rows[k-1];let a=0,b=0;
      for(let r=s;r;r&=r-1){
        const bit=r&-r,v=row[31-Math.clz32(bit)],prev=s^bit;
        a+=v*lo[prev];b+=v*hi[prev];
      }
      const carry=Math.floor(a/base);lo[s]=a-carry*base;hi[s]=b+carry;
    }
    let answer=0n;
    for(let s=1;s<N;s++)if(rank[s]===kmax){
      const t=rev[last^s];
      if(n%2===0&&t<s)continue;
      const a=BigInt(hi[s])*B+BigInt(lo[s]),b=BigInt(hi[t])*B+BigInt(lo[t]);
      answer+=(n%2===0&&t!==s?2n:1n)*a*b;
    }
    return answer;
  };
}
module.exports={makePermanent};
