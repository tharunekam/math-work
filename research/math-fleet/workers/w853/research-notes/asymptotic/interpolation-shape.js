"use strict";
function verify(profile,N0,Z0,part=1,parts=1){
 if(N0>=51 && N0<58) require("./finite-shape-lower-sites").verify(profile);
 if(N0>=51 && N0<100) require("./finite-shape-sites").verify(profile);
 const V=1000000000n,G=BigInt(profile.units),C=256,M=profile.cells,u=profile.values.map(BigInt),U=[],L=[];
 for(let a=0;a<C;a++){const w=u.slice(a*M/C,(a+1)*M/C);U[a]=w.reduce((a,b)=>a>b?a:b)+480n;L[a]=w.reduce((a,b)=>a<b?a:b)-480n;}
 const lower=L.map((la,a)=>L.map((lc,c)=>Number(V*la*lc*BigInt(Math.max(0,Math.abs(a-c)-1))/(G*G*BigInt(C*C)))));
 const ceil=(a,b)=>(a+b-1n)/b;
 // The constants below bound sqrt(2*3.65*.24/3000), D*q/n, and the midpoint error.
 const one=1000000n,N=BigInt(N0),z=BigInt(Z0),fz=1000n;
 const rootup=(A,B)=>{let l=0n,h=1n;while(h*h*B<A)h*=2n;while(h-l>1n){let m=(l+h)/2n;if(m*m*B>=A)h=m;else l=m;}return h;};
 const E=rootup(2n*365n*z*one*one,100n*fz*N),D=ceil(414n*z*one,100n*fz*N);
 
 const quad=ceil(V*167025n,40000n*N); // 10^9*(4*2.55+2.55^2)/(4*3000) rounded up
 let min=V,max=0n,minPair=[],maxPair=[];
 for(let a=0;a<C;a++)for(let b=a;b<C;b++){
   let s=0;for(let k=0;k<C;k++)s+=Math.min(lower[a][k],lower[b][k]);
   const natural=(BigInt(s)-quad)*(one-200n)/one;
   const loss=ceil(V*(U[a]+U[b])*(E+D)*BigInt(part),2n*G*(one-100n)*BigInt(parts));
   const ov=natural-loss;if(ov<min){min=ov;minPair=[a,b];}
   const w=BigInt(b-a+1)*one+ceil(rootup(z*one*one,fz)*BigInt(part),BigInt(parts))*BigInt(C),wden=one*BigInt(C);
   const entry=ceil(V*U[a]*U[b]*(w<wden?w:wden)*one,G*G*wden*(one-200n));
   if(entry>max){max=entry;maxPair=[a,b];}
 }
 
 return {fixedPointScale:String(V),coarseCells:C,minimumRawOverlap:String(min),minimumPair:minPair,maximumRawEntry:String(max),maximumPair:maxPair};
}
module.exports={verify};
