// Exact independent BigInt recurrence/integral enclosure, using the Euler
// constant enclosure proved by verify.py; all mesh coordinates are integers.
const S=10n**18n,K=10000,J=100000,N=8*K;
const k=BigInt(K),j=BigInt(J),ceil=(a,b)=>(a+b-1n)/b;
const E0=1781063512635440606n,E1=1781081323359798414n;
const C0=2n*E0,C1=2n*E1,C2=ceil(8n*E1*E1,S);
const FL=[0n],FU=[0n],fL=[0n],fU=[0n],HL=[0n],HU=[0n],SU=[0n];
let r0=S,r1=S;
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
for(let i=1;i<=N;i++){
  const t=BigInt(i);
  FL[i]=i<=3*K?C0*k/t:((t-1n)*FL[i-1]+fL[i-1-K])/t;
  FU[i]=i<=3*K?ceil(C1*k,t):ceil((t-1n)*FU[i-1]+fU[i-K],t);
  fL[i]=i<=2*K?0n:((t-1n)*fL[i-1]+FL[i-K])/t;
  fU[i]=i<=2*K?0n:ceil((t-1n)*fU[i-1]+FU[i-1-K],t);
  FL[i]=max(S,FL[i]);fU[i]=min(S,fU[i]);
  if(i>1){FU[i]=min(FU[i],FU[i-1]);fL[i]=max(fL[i],fL[i-1]);}
  if(FL[i]>FU[i]||fL[i]>fU[i])throw Error('linear interval');
  if(i>2*K){
    const den=t*t*(t-1n)*(t-1n),num=k*k*(2n*t-1n);
    r0-=ceil(num*HU[i-2*K],den);r1-=num*HL[i-1-2*K]/den;
  }
  HL[i]=r0*t*t/(k*k);HU[i]=ceil(r1*t*t,k*k);
  if(HL[i]<=0n||HL[i]>HU[i])throw Error('Dickman interval');
  SU[i]=ceil(C2*S,HL[i]);if(i>1)SU[i]=min(SU[i],SU[i-1]);
}
// a=.103,b=.596,c=.448,A=.4998,B=.9999.  Integral cell weight
// (1/l-1/b)/J=(59600-i)/(59600*i), l=i/J.
const start=10300,split=44800,end=59600;
const ratio=ceil(1000n*S*S,103n*E0);
let I1=0n,I2=0n;
for(let i=start;i<end;i++){
 const t=BigInt(i),wNum=BigInt(end-i),wDen=BigInt(end)*t;
 if(i<split){const idx=Number((49980n-(t+1n))*k/10300n);I1+=ceil(wNum*FU[idx],wDen);}
 else {const idx=Number((99990n-(t+1n))*k/10300n);I2+=ceil(wNum*SU[idx]*ratio,wDen*S);}
}
const f=fL[Number(49980n*k/10300n)],eta=S/2000n;
// 2.0001/.596-1 = 14041/5960.
const threshold=ceil(14041n*S,5960n)+ceil((I1+I2+eta)*S,f-eta);
if(threshold>=4n*S)throw Error('threshold not below four');
// Independent fast doubling modular calculation of full image sets.
function fib(n,p){if(n===0)return [0,1];const [a,b]=fib(Math.floor(n/2),p),c=(a*((2*b-a+p)%p))%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d];}
let images=0,pair_visits=0;
for(const [p,P] of [[13,28],[37,76]]){
 const [a,b]=fib(P,p);if(a!==0||b!==1)throw Error('period');
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){
   const v=new Set();for(let s=i;s<P;s+=4)for(let t=j;t<P;t+=4){const a=fib(s,p)[0],b=fib(t,p)[0];v.add((a+b*b)%p);pair_visits++;}
   if(v.size!==p)throw Error('not onto');images++;
 }
}
console.log(JSON.stringify({scale:String(S),grid:K,integral_grid:J,recurrence_rows:N,integral_cells:end-start,f_lower:String(f),I1_upper:String(I1),I2_upper:String(I2),threshold_upper_scaled:String(threshold),full_images:images,ordered_modular_pairs:pair_visits,e_gamma_bounds_from:'verify.py',exit:0},null,2));
