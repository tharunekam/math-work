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



const unit=1000000000n,F=1000001n,G=1000000n;
function floor(x,y){return x>=0n?x/y:-((-x+y-1n)/y);}
function ceil(x,y){return -floor(-x,y);}
function verify(first,last){
 let low=0n,high=0n,rstd=0n,where=[];
 for(let n=first;n<=last;n++){const a=approximate(n),N=BigInt(n),bounds=[],rs=Array(n).fill(0n),R0=311n*unit/1000n;
  for(let d=0;d<n;d++){
   let s=0n,u=0n;
   for(let i=0;i+d<n;i++){const v=a[i]*a[i+d];s+=v;u+=v*v;
    const den=N*unit**2n*F*F,den2=N*unit**2n*G*G,lo=floor(unit*(den2-v*BigInt(d)*F*F),den2),hi=ceil(unit*(den-v*BigInt(d)*G*G),den);
    const hi2=lo*lo>hi*hi?lo*lo:hi*hi;const min2=lo<=0n&&0n<=hi?0n:(lo*lo<hi*hi?lo*lo:hi*hi);
    if(!d){rs[i]=[min2,hi2];}else{rs[i][0]+=min2;rs[i][1]+=hi2;rs[i+d][0]+=min2;rs[i+d][1]+=hi2;}
   }
   const lo=floor(s*G**2n,unit*F**2n)-ceil(BigInt(d)*u*F**4n,N*unit**3n*G**4n);
   const hi=ceil(s*F**2n,unit*G**2n)-floor(BigInt(d)*u*G**4n,N*unit**3n*F**4n);
   bounds.push([lo,hi]);if(d>=2){const h=hi-bounds[d-1][0],l=lo-bounds[d-1][1];if(h>high){high=h;where=[n,d];}if(l<low)low=l;}
  }
  let sum=0n;for(const [rL,rH] of rs){const x=floor(rL,N*unit)-R0,y=ceil(rH,N*unit)-R0;sum+=x*x>y*y?x*x:y*y;}
  const avg=ceil(sum,N);if(avg>rstd)rstd=avg;
 }
 if(high>3330n*unit/1000n||low< -17800n*unit/1000n)throw Error('weighted adjacent lag');
 if(rstd*10000n**2n>800n**2n*unit**2n)throw Error('centered row variance');
 return {orders:[first,last],lagUpper:String(high),lagLower:String(low),worstAt:where,rowVarianceSquaredBillionths:String(ceil(rstd,unit)),rowStandardDeviationCap:'.08',units:String(unit)};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));