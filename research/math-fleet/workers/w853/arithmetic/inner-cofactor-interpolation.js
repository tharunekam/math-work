"use strict";
function cofactorWindows(n){
 const L=BigInt(2*n*(n-1).toString(2).length+n+2),base=1n<<L,mask=base-1n;
 const mat=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
  const d=Math.abs(i-j),a=(d===1?2:d===2?1:d);
  return BigInt(d)+base*BigInt(a);
 }));
 const size=2**n,pop=new Uint8Array(size),prefix=Array(size).fill(0n),suffix=Array(size).fill(0n);
 prefix[0]=1n;suffix[size-1]=1n;
 for(let m=1;m<size;m++){pop[m]=pop[m&(m-1)]+1;const i=pop[m]-1;for(let b=m;b;b&=b-1){const t=b&-b;prefix[m]+=prefix[m^t]*mat[i][31-Math.clz32(t)];}}
 const all=size-1,C=Array.from({length:n},()=>Array(n).fill(0n));
 for(let m=all-1;m>=0;m--){const i=pop[m];for(let b=all^m;b;b&=b-1){const t=b&-b,j=31-Math.clz32(t),next=suffix[m|t];
  suffix[m]+=next*mat[i][j];
  if(j-i===1||j-i===2)C[i][j]+=prefix[m]*next;
 }}
 function digits(x){const a=[];for(let i=0;i<n;i++){a.push(x&mask);x>>=L;}if(x)throw Error('degree');return a;}
 let negative=[],zero=0,positive=0;
 for(let i=0;i<n-2;i++){
  const a=digits(C[i][i+1]),b=digits(C[i+1][i+2]),c=digits(C[i][i+2]);
  for(let k=0;k<n;k++){const d=a[k]+b[k]-2n*c[k];if(d<0n)negative.push([i,k,String(d)]);else if(d===0n)zero++;else positive++;}
 }
 return {n,positive,zero,negative};
}
module.exports={cofactorWindows};
if(require.main===module)console.log(JSON.stringify(cofactorWindows(Number(process.argv[2]))));
