"use strict";
function plan(N,M,maxDim=7) {
 function iroot(n,e){if(n<2n)return n;const k=BigInt(e);let hi=1n<<BigInt(Math.ceil(n.toString(2).length/e)),lo=0n;while(hi-lo>1n){const x=(hi+lo)>>1n;if(x**k<=n)lo=x;else hi=x;}return hi**k<=n?hi:lo;}
 const top=iroot(N,2),out=[];let A=M;
 while(A<=top){let best=null;
  for(let l=2;l<=maxDim;l++)for(let h=1;h<l;h++){
   const L=BigInt(l),H=BigInt(h),K=L*(L-1n),den=L**L*2n**(K/2n)*N**(H*(H+1n));
   const num=A**(2n*H*L)-1n;if(num<den)continue;
   const X=iroot(num/den,Number(K)),B=(X+1n)*M-1n;
   if(B<A)continue;const end=B<top?B:top;
   if(!best||end>best.end||(end===best.end&&l<best.l))best={end,l,h,X:end/M};
  }
  if(!best)break;
  out.push({lower:String(A),upper:String(best.end),X:String(best.X),multiplicity:best.h,dimension:best.l});A=best.end+1n;
  if(out.length>100)throw Error("excessive plan");
 }
 return {through:String(A-1n),target:String(top),complete:A>top,intervals:out};
}
module.exports={plan};
