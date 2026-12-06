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


const U=1000000000n,W=1000000n,F=1000001n,G=1000000n;
function floor(x,y){return x>=0n?x/y:-((-x+y-1n)/y);}
function ceil(x,y){return -floor(-x,y);}
function dimension(n){
 const a=approximate(n),N=BigInt(n),ld=N*U*U*G*G,hd=N*U*U*F*F,sums=Array(7).fill(0n);
 for(let i=0;i<n;i++)for(let j=i;j<n;j++){
   const p=a[i]*a[j]*BigInt(j-i),lo=floor((ld-p*F*F)*W,ld),hi=ceil((hd-p*G*G)*W,hd);
   const abs=-lo>hi?-lo:hi,mult=i===j?1n:2n;
   sums[3]+=mult*hi**3n;sums[4]+=mult*abs**4n;sums[5]+=mult*hi**5n;sums[6]+=mult*abs**6n;
 }
 const caps=[66000000n,160000000n,74000000n,104000000n],out=[];
 for(let j=3;j<=6;j++){const v=ceil(U*sums[j],N*N*W**BigInt(j));if(v>caps[j-3])throw Error("moment "+j+" at "+n);out.push(String(v));}
 return {n,upperBillionths:out};
}
function verify(first,last){const rows=[],maxima=[0n,0n,0n,0n];for(let n=first;n<=last;n++){const row=dimension(n);rows.push(row);row.upperBillionths.forEach((x,j)=>{if(BigInt(x)>maxima[j])maxima[j]=BigInt(x);});}return {first,last,powers:[3,4,5,6],upperBillionths:maxima.map(String),rows};}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));