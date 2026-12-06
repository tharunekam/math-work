"use strict";
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}



const U=1000000000n,F=1000001n,G=1000000n;
function cap(n0,n1){
 let hil=0n,neg=0n,pos=0n,where=[];
 const W=1000000000n;const ceil=(a,b)=>(a+b-1n)/b;
 for(let n=n0;n<=n1;n++){
  const a=approximate(n),N=BigInt(n),mx=a.reduce((x,y)=>x>y?x:y);
  // Each true product a_i a_j differs from the trial product by
  // at most (F²-G²)/G² times mx²/U². Four products enter a two-sided difference.
  const err=ceil(4n*(F*F-G*G)*mx*mx,W*G*G);
  for(let d=1;d<n;d++){
   let sq=0n;
   for(let i=0;i<n;i++){
    let b=0n;if(i-d-1>=0)b+=a[i-d]-a[i-d-1];if(i+d+1<n)b+=a[i+d]-a[i+d+1];
    const val=a[i]*b;
    const mag=ceil(val<0n?-val:val,W)+err;sq+=mag*mag;
    const adverse=ceil(val<0n?-val:0n,W)+err,fav=ceil(val>0n?val:0n,W)+err;
    if(N*adverse>neg)neg=N*adverse;if(N*fav>pos)pos=N*fav;
   }
   if(N*sq>hil){hil=N*sq;where=[n,d];}
  }
 }
 const upperHil=ceil(1000000n*hil,4n*W*W),upperNeg=ceil(1000n*neg,2n*W),upperPos=ceil(1000n*pos,2n*W);
 if(upperHil>5350n**2n||upperNeg>2940n||upperPos>10000n)throw Error('smooth path envelope');
 return {orders:[n0,n1],sqrtNHalfNormCap:'5.350',negativeSiteCap:'2.940',positiveSiteCap:'10.000',squaredHalfNormMillionths:String(upperHil),negativeThousandths:String(upperNeg),positiveThousandths:String(upperPos),attainingNorm:where};
}
module.exports={verify:cap};
if(require.main===module)console.log(JSON.stringify(cap(Number(process.argv[2]),Number(process.argv[3])),null,2));
