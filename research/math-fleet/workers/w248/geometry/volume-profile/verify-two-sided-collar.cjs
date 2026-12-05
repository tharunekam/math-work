'use strict';
const F=10n**12n,ceil=(a,b)=>(a+b-1n)/b,lo=(a,b)=>a*b/F,hi=(a,b)=>ceil(a*b,F);
function hyper(j,J){
 const t=2n*BigInt(j)*F/BigInt(J);let a=F,b=F,ls=F,us=F;
 for(let m=1;m<=26;m++){a=lo(a,t)/BigInt(m);b=ceil(hi(b,t),BigInt(m));ls+=a;us+=b;}
 us+=ceil(hi(b,t),27n)*2n;
 const il=F*F/us,iu=ceil(F*F,ls);
 return [(ls+il)/2n,ceil(us+iu,2n),(ls-iu)/2n>0n?(ls-iu)/2n:0n,ceil(us-il,2n)];
}
function test(){
 const J=8192,P=4096,B=430000000000n,bmin=407000000000n,lam=ceil(975n*F,4096n),lamLo=975n*F/4096n;
 const g=[],hs=[],acc=Array.from({length:8},()=>Array(J+1).fill(0n));
 for(let i=0;i<=J;i++){g.push(BigInt(J-i)**2n*F/(2n*BigInt(J)**2n));hs.push(hyper(i,J));}
 // For exact g values use a lower index floor and upper value floor+1.
 for(let i=J-1;i>=0;i--){
  const g0=g[i]+1n,g1=g[i+1],v0=[g1,lo(g1,g1)],v1=[g0,hi(g0,g0)];
  for(let s=0;s<2;s++)for(let e=0;e<2;e++){
   const k=4*s+2*e;
   acc[k][i]=acc[k][i+1]+lo(v0[e],hs[i][2*s])*2n/BigInt(J);
   acc[k+1][i]=acc[k+1][i+1]+ceil(2n*hi(v1[e],hs[i+1][2*s+1]),BigInt(J));
  }
 }
 const L=acc[1][0],G=acc[5][0],Dd=acc[2][0],Sd=acc[7][0];let best=F,idx=-1;
 for(let i=0;i<P;i++){
  const p0=BigInt(i)*F/BigInt(2*P),p1=ceil(BigInt(i+1)*F,BigInt(2*P));
  const klo=lo(bmin,F-2n*p1),khi=hi(B,F-2n*p0);
  // For fixed p the loss is nonincreasing in k, since the inner coefficient dominates.
  let loss=hi(2n*(F-p0),L)-Dd-lo(klo,lo(2n*(F-p1),acc[4][0])-Sd);
  let l=-1,r=J;while(r-l>1){const m=(l+r)>>1;if(BigInt(J-m)**2n*F<=4n*BigInt(J)**2n*p1)r=m;else l=m;}
  const outer=hi(2n*p1,acc[1][r])-acc[2][r],outerS=hi(2n*p1,acc[5][r])-acc[6][r];
  loss+=outer+hi(klo,outerS);if(r>0)loss+=ceil(6n*F,BigInt(J));
  // 2*energy integral equals L for g(t)=(2-t)^2/8, t in [0,2].
  const mean=L+hi(khi,G),pvar=hi(p1,F-p0);
  const upper=hi(B,L+hi(lam,loss+hi(hi(B,pvar),hi(mean,mean))));
  const diff=lamLo-upper;if(diff<best){best=diff;idx=i;}
 }
 if(best<=0n)throw Error('collar gap '+best);
 return {timeCells:J,areaCells:P,scaledMargin:best.toString(),leastCell:idx};
}
console.log(JSON.stringify(test()));
