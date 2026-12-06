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
 const K=P,ke=e;step();
 const tr=I.reduce((v,i)=>v+P[i][i],0n), mid=Number(tr)/(2*n*Number(U)), c=I.map(i=>Number(P[i][i])/Number(U));
 let x=I.map(()=>0);for(let it=0;it<36;it++){let y=I.map(i=>c[i]-2*mid+I.reduce((u,j)=>u+Number(X[i][j])/Number(U)*x[j],0));const mean=y.reduce((a,b)=>a+b,0)/n;x=y.map((v,i)=>(v+y[n-1-i])/2-mean);}
 const h0=x.map(v=>BigInt(Math.round(Number(U)*(v+mid))));if(!h0.every((v,i)=>v===h0[n-1-i]))throw Error("even adjoint proposal");
 let er2=0n;for(const i of I){let lo=h0[i]*U,hi=lo;for(const j of I){const d=BigInt(Math.abs(i-j)),v=h0[j],l=down(d*L[i][j],N*N),u=up(d*H[i][j],N*N);lo+=v*(v<0n?u:l);hi+=v*(v<0n?l:u);}
 const err=max(abs(P[i][i]-e-up(hi,U)),abs(P[i][i]+e-down(lo,U)));er2+=err*err;}
 const eh=up(1000n*root(er2),765n),HH=[null],vec=[null];let supH=0n,supK=0n;
 for(const i of I){supH=max(supH,abs(h0[i])+eh);supK=max(supK,K[i][i]+ke);}
 for(let d=1;d<n;d++){let gaplo=0n,gaphi=0n;const v=I.map(()=>[0n,0n]);for(let i=0;i+d<n;i++){
 const j=i+d,m=K[i][j]+h0[i]+h0[j],pl=m-ke-2n*eh,ph=m+ke+2n*eh,l=down(pl*(pl<0n?H[i][j]:L[i][j]),U),h=up(ph*(ph<0n?L[i][j]:H[i][j]),U);
 gaplo-=2n*h;gaphi-=2n*l;v[i][0]+=l;v[i][1]+=h;v[j][0]+=l;v[j][1]+=h;}HH[d]=[gaplo,gaphi];vec[d]=v;}
 if(p===1 && lastPower===1)return {n,unit:Number(U),lagValues:HH.map(v=>v&&v.map(Number))};let lag=null,gram=0n;for(let d=1;d<n-1;d++){const low=HH[d][0]-HH[d+1][1];lag=lag===null?low:min(lag,low);let m=0n;for(const i of I){const a=vec[d][i],b=vec[d+1][i],k=max(abs(a[0]-b[1]),abs(a[1]-b[0]));m+=k*k;}gram=max(gram,m);}
 const tuple=[tr-N*e,lag,root(gram),supH,supK,eh].map(Number);if(tuple.some(v=>!Number.isSafeInteger(v)))throw Error("output interval magnitude");out[p]=tuple;
 }
 return {n,unit:Number(U),powers:out};
}
function verify(first,last){const rows=[];for(let n=first;n<=last;n++)rows.push(one(n));const powers=rows[0].powers.map((row,p)=>row&&row.map((x,j)=>(j<=1?Math.min:Math.max)(...rows.map(v=>v.powers[p][j]))));return {first,last,unit:Number(U),powers,rows};}
module.exports={one,verify};
