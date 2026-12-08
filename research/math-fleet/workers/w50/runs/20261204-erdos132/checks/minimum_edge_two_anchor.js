"use strict";
function replay(){
 const pow=k=>4n**BigInt(k),L=Array.from({length:27},(_,k)=>pow(k)),isPow=n=>{if(n<1n)return false;while(n%4n===0n)n/=4n;return n===1n};
 let sym=0,mixB=0,mixC=0,double=0,distinct=0,maxS=0,maxB=0,maxC=0,maxD=0,oneW=0,zeroW=0;
 const rows=[];
 for(let k=0;k<=12;k++){
   const D=pow(k+1)-1n;let ns=0,nb=0,nc=0,nd=0;
   for(const U of L)for(const V of L){
     let X=(U-V)/3n,YY=4n*U-(X+3n)**2n;
     if((U-V)%3n===0n&&YY>=0n&&((X-1n)**2n+YY)%4n===0n&&isPow(((X-1n)**2n+YY)/4n)){nd+=YY===0n?1:2;double++}
     for(const Q of L){
       const Xs=U+V-(D-1n)/2n-2n*Q;
       if(D*Xs**2n+(V-U)**2n===D*(2n*(U+V)-D)){ns++;sym++}
       const Xb=U-V-2n,Yb=16n*U-(Xb+6n)**2n;
       if(Yb>=0n&&(Xb**2n+Yb+4n*D-16n*Q)**2n===16n*D*Yb){nb++;mixB++}
       const Xc=2n*(U-V-2n),Yc=16n*U-(Xc+6n)**2n;
       if(Yc>=0n&&(Xc**2n+Yc+4n*D-16n*Q)**2n===16n*D*Yc){nc++;mixC++}
     }
   }
   if(ns>4||nb>4||nc>3||nd>2)throw Error("candidate count "+JSON.stringify({k,ns,nb,nc,nd}));
   maxS=Math.max(maxS,ns);maxB=Math.max(maxB,nb);maxC=Math.max(maxC,nc);maxD=Math.max(maxD,nd);rows.push({k,symmetric:ns,mixed_B:nb,mixed_C:nc,double_extrapolate:nd});
 }
 for(let i=0;i<=12;i++)for(let j=i+1;j<=12;j++){
   const a=pow(i),b=pow(j),den=a-b;
   for(const U of L)for(const V of L){
     distinct++;const num=den-(U-V);
     if(num===0n){if(U!==a||V!==b)throw Error("zero w");zeroW++;continue}
     const numQ=num*num*a*b,denQ=den*den;
     if(numQ%denQ!==0n||!isPow(numQ/denQ))continue;
     const Q=numQ/denQ;
     if((U-Q)*den!==a*(den-num)||(V-Q)*den!==b*(den-num))continue;
     if(num!==den)throw Error("nontrivial w");
     oneW++;
   }
 }
 return {scope:"bounded arithmetic corroboration, not kernel verification",k_max:12,radius_exponent_max:26,symmetric_survivors:sym,mixed_B_survivors:mixB,mixed_C_survivors:mixC,double_extrapolate_surviving_patterns:double,distinct_axis_radius_pairs_tested:distinct,zero_w:zeroW,one_w:oneW,max_S:maxS,max_B:maxB,max_C:maxC,max_D:maxD,rows,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
