"use strict";
const Q=1000000000000n,Z=1000000000n,G=1000000n,F=1000001n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ce=(a,b)=>-fl(-a,b);
const abs=a=>a<0n?-a:a,max=(a,b)=>a>b?a:b;
function mul(x,y){const r=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]].sort((a,b)=>a<b?-1:a>b?1:0);return[fl(r[0],Q),ce(r[3],Q)];}
function slopes(n,cal,full=false){
 const w=cal.profile(n);cal.certifyScale(w);const d=BigInt(n)**2n*Z*Z,one=f=>Array.from({length:n},(_,i)=>f(i));
 const coeff=one(i=>one(j=>[fl(Q*w[i]*w[j]*G*G,d*F*F),ce(Q*w[i]*w[j]*F*F,d*G*G)]));
 const S=one(i=>one(j=>coeff[i][j].map(x=>x*BigInt(Math.abs(j-i))))),r=S.map(row=>row.reduce(([l,h],x)=>[l+fl(x[0]**2n,Q),h+ce(x[1]**2n,Q)],[0n,0n]));
 const mu=r.reduce((s,[l,h])=>s+l+h,0n)/BigInt(2*n),rsquare=r.reduce((s,[l,h])=>s+ce(max(abs(l-mu),abs(h-mu))**2n,Q),0n),rmax=r.reduce((s,row)=>max(s,row[1]),0n);
 let op=0n,entry=0n;const D=one(k=>one(i=>[0n,0n]));
 for(let i=0;i<n;i++){let U=0n;for(let j=0;j<n;j++){const x=S[i][j],v=[x[0]-mu,x[1]-mu],a=max(abs(v[0]),abs(v[1]));entry=max(entry,a);U+=ce(x[1]*a,Q);const z=mul(v,coeff[i][j]),k=Math.abs(j-i);D[k][i][0]+=z[0];D[k][i][1]+=z[1];}op=max(op,U);}
 const T=D.map(v=>v.reduce(([a,b],[l,h])=>[a+l,b+h],[0n,0n]));let scalarLag=0n,rowLagSq=0n;
 for(let k=1;k<n-1;k++){scalarLag=max(scalarLag,max(abs(T[k][0]-T[k+1][1]),abs(T[k][1]-T[k+1][0])));let norms=0n;
  for(let i=0;i<n;i++){const x=D[k][i],y=D[k+1][i],z=max(abs(x[0]-y[1]),abs(x[1]-y[0]));norms+=ce(z*z,Q);}rowLagSq=max(rowLagSq,norms);}
 if(full)return {T,D};return Object.fromEntries(Object.entries({unit:Q,mu,rmax,centeredRowSquared:rsquare,Uoperator:op,entry,scalarLag,rowLagSquared:rowLagSq}).map(([k,x])=>[k,String(x)]));
}
module.exports={slopes};