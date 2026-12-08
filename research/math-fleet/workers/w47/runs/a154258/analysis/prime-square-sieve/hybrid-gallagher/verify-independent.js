'use strict';
// Independent fixed-point integer recurrence, no Fraction/float arithmetic.
// Published DHR alpha/beta brackets and the coarse enclosure 25.37<C<25.39
// (verified by verify.py using independent rational harmonic/log/exp series).
const K=8000, k=BigInt(K), N=11*K, S=10n**18n;
const C0=2537n*S/100n, C1=2539n*S/100n;
const ceil=(n,d)=>{if(n<0n||d<=0n)throw Error('sign');return (n+d-1n)/d};
const max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b;
const HL=Array(N+1).fill(0n),HU=HL.slice(),FL=HL.slice(),FU=HL.slice(),fL=HL.slice(),fU=HL.slice();
let rl=S,rh=S;
for(let i=1;i<=N;i++){
 const b=BigInt(i),a=b-1n,A=a*a,B=b*b,d=B-A;
 if(100*i<=535*K){
  if(i>2*K){
   const den=A*B,num=k*k*d;
   rl-=ceil(num*HU[i-2*K],den);rh-=num*HL[i-1-2*K]/den;
  }
  HL[i]=rl*B/(k*k);HU[i]=ceil(rh*B,k*k);
  if(HL[i]<=0n)throw Error('H');
  FL[i]=C0*S/HU[i];FU[i]=ceil(C1*S,HL[i]);
 }else if(100*i<=536*K){FL[i]=A*FL[i-1]/B;FU[i]=FU[i-1];}
 else{FL[i]=(A*FL[i-1]+d*fL[i-1-K])/B;FU[i]=ceil(A*FU[i-1]+d*fU[i-K],B);}
 FL[i]=max(S,FL[i]);if(i>1)FU[i]=min(FU[i],FU[i-1]);
 if(100*i>426*K){
  if(100*i>427*K)fL[i]=(A*fL[i-1]+d*FL[i-K])/B;
  fU[i]=ceil(A*fU[i-1]+d*FU[i-1-K],B);
 }
 fL[i]=max(fL[i],fL[i-1]);fU[i]=min(S,fU[i]);
 if(FL[i]>FU[i]||fL[i]>fU[i])throw Error('enclosure '+i);
}
function certify(un,ud,vn,vd,r,etaDen){
 const sn=vn*(un-ud),sd=vd*un;
 const j0=k*sn/sd,je=k*(vn-vd)/vd;
 if(k*(vn-vd)%vd||k*vn%vd||j0<=0n)throw Error('grid');
 let I=0n;
 for(let j=j0;j<je;j++){
  const b=j+1n;
  const wn=vd*((ud-un)*vn*k+un*b*vd),wd=ud*vn*(vn*k-b*vd);
  const dn=j===j0?b*sd-k*sn:1n,dd=j===j0?k*sd:k;
  I+=ceil(FU[Number(j)]*wn*dn,wd*dd);
 }
 const f=fL[Number(k*vn/vd)];
 const threshold=ceil((4001n*un-1000n*ud)*S,1000n*ud)+ceil((I+ceil(S,etaDen))*S,f);
 if(threshold>=r*S)throw Error('threshold '+threshold);
 return {U:`${un}/${ud}`,V:`${vn}/${vd}`,r:String(r),f_lower_scaled:String(f),integral_upper_scaled:String(I),eta:`1/${etaDen}`,threshold_upper_scaled:String(threshold)};
}
console.log(JSON.stringify({mesh:K,scale:String(S),grid_checks:N,C_lower_scaled:String(C0),C_upper_scaled:String(C1),certificates:[certify(53n,50n,11n,1n,5n,100n),certify(107n,100n,39n,4n,5n,200n),certify(121n,100n,59n,10n,6n,100n)],exit:0},null,2));
