'use strict';
function verifyScale(natural){
 const Q=10n**12n,n=natural.n,N=BigInt(n),c=natural.scale.map(BigInt),A=c.map((v,i)=>c.map((w,j)=>v*w*BigInt(Math.abs(i-j)))),W=N*N*Q*Q,rows=A.map(r=>r.reduce((s,v)=>s+v,0n)),mn=(a,b)=>a<=b?a:b,mx=(a,b)=>a>=b?a:b;
 const m=rows.reduce(mn),M=rows.reduce(mx),D=3n*m-2n*M;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(3n*A[i].reduce((sum,v,k)=>sum+mn(v,A[j][k]),0n)<M)throw Error('overlap below one third');
 if(D<=0n||Q*W*D<(Q-20n)*M*M||Q*W*M>(Q+20n)*m*D)throw Error('true pair scale envelope');
 const ceil=(a,b)=>(a+b-1n)/b;return {rowLow:String(m),rowHigh:String(M),den:String(W),overlapLower:'1/3',pairLoTrillionths:String(Q*W*D/(M*M)),pairHiTrillionths:String(ceil(Q*W*M,m*D))};
}
module.exports={verifyScale};
