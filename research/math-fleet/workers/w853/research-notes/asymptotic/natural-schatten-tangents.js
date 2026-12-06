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


const U=10n**13n,Z=10n**9n,F=1000001n,G=1000000n;
const up=(a,b)=>a<0n?a/b:(a+b-1n)/b,down=(a,b)=>-up(-a,b),abs=a=>a<0n?-a:a;
const max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
function root(a){if(!a)return 0n;let l=0n,h=1n<<BigInt(Math.ceil(a.toString(2).length/2));while(h-l>1n){const m=(h+l)/2n;if(m*m<a)l=m;else h=m;}return h;}
function one(n,lastPower=13){
 const N=BigInt(n),A=approximate(n),I=Array.from({length:n},(_,j)=>j),L=I.map(i=>I.map(j=>down(A[i]*A[j]*G*G*U,Z*Z*F*F))),H=I.map(i=>I.map(j=>up(A[i]*A[j]*F*F*U,Z*Z*G*G)));
 const X=I.map(i=>I.map(j=>down(U*(N*Z*Z-BigInt(Math.abs(i-j))*A[i]*A[j]),N*N*Z*Z)));
 let e=0n,rho=0n;for(let i=0;i<n;i++){let sum=0n;for(let j=0;j<n;j++){const d=BigInt(Math.abs(i-j)),h=up(N*U-d*L[i][j],N*N),l=down(N*U-d*H[i][j],N*N);sum+=max(abs(h),abs(l));e=max(e,max(h-X[i][j],X[i][j]-l));}rho=max(rho,sum);}
 const e1=e,out=[];let P=X;
 function step(){let mx=0n;for(const r of P)mx=max(mx,r.reduce((z,v)=>z+abs(v),0n));const w=I.map(i=>I.map(j=>{let m=0n;for(let k=0;k<n;k++)m+=P[i][k]*X[k][j];return m/U;}));
  e=up(e*rho+mx*e1,U)+1n;P=w;
 }
 for(let p=1;p<=lastPower;p++){if(!(p%2)){step();continue;}
 const HH=[null],vec=[null];let peak=0n;
 for(let d=1;d<n;d++){let gaplo=0n,gaphi=0n;const v=I.map(()=>[0n,0n]);for(let i=0;i+d<n;i++){
   const j=i+d,pl=P[i][j]-e,ph=P[i][j]+e,l=down(pl*(pl<0n?H[i][j]:L[i][j]),U),h=up(ph*(ph<0n?L[i][j]:H[i][j]),U);
   gaplo-=2n*h;gaphi-=2n*l;v[i][0]+=l;v[i][1]+=h;v[j][0]+=l;v[j][1]+=h;
  }HH[d]=[gaplo,gaphi];vec[d]=v;}
 for(const row of P)for(const v of row)peak=max(peak,N*(abs(v)+e));
 let lag=null,gram=0n;for(let d=1;d<n-1;d++){const l=HH[d][0]-HH[d+1][1];lag=lag===null?l:min(lag,l);
  let v=0n;for(let i=0;i<n;i++){const a=vec[d][i],b=vec[d+1][i],m=max(abs(a[0]-b[1]),abs(a[1]-b[0]));v+=m*m;}gram=max(gram,v);}
 step();const tr=I.reduce((v,i)=>v+P[i][i],0n),dev=I.reduce((v,i)=>v+(abs(N*P[i][i]-tr)+N*e)**2n,0n);
 const tuple=[tr-N*e,tr+N*e,root(up(dev,N)),lag,peak,root(gram)].map(Number);if(tuple.some(v=>!Number.isSafeInteger(v)))throw Error("output interval magnitude");out[p]=tuple;
 }
 return {n,unit:Number(U),powers:out};
}
function verify(first,last){const rows=[];for(let n=first;n<=last;n++)rows.push(one(n));const powers=rows[0].powers.map((row,p)=>row&&row.map((x,j)=>(j===0||j===3?Math.min:Math.max)(...rows.map(v=>v.powers[p][j]))));return {first,last,unit:Number(U),powers,rows};}
module.exports={one,verify};
