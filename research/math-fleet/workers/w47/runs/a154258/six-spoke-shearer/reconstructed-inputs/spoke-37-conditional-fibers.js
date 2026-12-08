"use strict";
function conditionalLocal(prime,mode,core,q) {
 const T=2*mode*core*q,B=T/q,mod=BigInt(prime),F=[0,1];
 for(let i=2;i<=T+1;i++)F[i]=(F[i-1]+F[i-2])%prime;
 if(F[T]!==0||F[T+1]!==1)throw Error("wrong Fibonacci return");
 const square=F.slice(0,T).map(x=>Number(BigInt(x)**2n%mod));
 const S=Array.from({length:B},(_,i)=>Array.from({length:q},(_,j)=>F[i+B*j]));
 const U=Array.from({length:B},(_,i)=>Array.from({length:q},(_,j)=>square[i+B*j]));
 const best=Array.from({length:2},()=>Array(6).fill(0)),witness=Array.from({length:2},()=>Array(6).fill(null));let cells=0;
 const sorted=new Float64Array(q*q);
 for(let a=0;a<B;a+=2){if(mode===3&&a%3===0)continue;
  for(let b=0;b<B;b++){const counts=new Map();let max=0,at=null,i=0;
   for(const x of S[a])for(const y of U[b]){const s=x+y;const z=s>=prime?s-prime:s;sorted[i++]=z;const n=1+(counts.get(z)||0);counts.set(z,n);if(n>max){max=n;at=z;}}
   sorted.sort();let peak=0,streak=0,prev=-1;for(const z of sorted){streak=z===prev?streak+1:1;prev=z;if(streak>peak)peak=streak;}if(peak!==max)throw Error("sorted/histogram mismatch");cells++;
   for(let h=0;h<2;h++){const ordinary=2+2*h;if((a-ordinary)%(mode===1?2:6)!==0)continue;
    for(let j=0;j<6;j++){if((b-j)%(mode===1?2:6)!==0)continue;
     if(max>best[h][j]){best[h][j]=max;witness[h][j]=[a,b,at];}}}
  }
 }
 if(best.flat().some(x=>x<1||x>q))throw Error("uncovered phase or ordinary injection");
 return {prime:String(prime),mode,core,q,phase_maxima:best,witnesses:witness,coset_pairs:cells,ordered_pairs:cells*q*q};
}
module.exports={conditionalLocal};
