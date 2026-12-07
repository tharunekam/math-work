"use strict";
const U=1000000n;
function isqrt(x){
  if(x<0n)throw Error("negative square root");
  if(x<2n)return x;
  let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));
  for(;;){const b=(a+x/a)/2n;if(b>=a)return a;a=b;}
}
function prefix(v){const p=[0n];for(const a of v)p.push(p.at(-1)+a);return p;}
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
function bound(n,budget){
 const N=BigInt(n),M=N-1n,N2=N*N,N3=N2*N,B=BigInt(budget),edge=N*M/2n;
 const rows=[];for(let h=0;h<=Math.floor((n-1)/2);h++){
  const H=BigInt(h),ones=n-1-2*h,positive=[];
  for(let j=1;j<=n-1-h;j++){positive.push(BigInt(j));if(j<=h)positive.push(BigInt(j));}
  const small=[0n,...positive],comp=[...positive,N],mean=edge-H*(M-H);
  rows.push({h,ones,H,small,comp,ps:prefix(small),pc:prefix(comp),minimum:mean,noncentral:N2-mean-isqrt(2n*H*B),mult:2*h+1===n?1n:2n});
 }
 const site=Array.from({length:n},(_,i)=>BigInt((i*(i+1)+(n-1-i)*(n-i))/2)).sort((a,b)=>a<b?-1:1),psite=prefix(site);
 let weakest=2n*U,worst=null;
 for(let cell=100;cell<400;cell++){
  const c=BigInt(cell)*10000n,C=c+10000n;
  let theta=0n,t=0n,upper=U;
  for(let iteration=0;iteration<20&&theta<U;iteration++){
   const K=C-theta,R=N*(U-theta),m=R/K,r=R%K,j=Number(m);
   const packed=(v,p)=>K*p[j]+(r?r*v[j]:0n);
   const pairR=K*K*(m**3n-m)/3n+K*r*m*(m+1n);
   const pair=theta*theta*psite[n]+2n*theta*packed(site,psite)+pairR;
   t=max(t,pair/(U*N3));
   const weights=Array.from({length:n},(_,i)=>theta+(i<j?K:i===j?r:0n));
   const sq=prefix(weights.map(x=>x*x));
   let doubleCross=0n,lowerGap=0n,upperGap=0n,lo=null,hi=0n,inverseSum=0n;
   for(const row of rows){
    const {h,H,ps,pc,small,comp,minimum,noncentral,mult}=row;
    if(h){
      doubleCross+=2n*weights[2*h-2]*weights[2*h-1];
      lowerGap+=max(N*U-2n*H*C,(N-2n*H)*theta);
      upperGap+=min(N*U-2n*H*theta,(N-2n*H)*C);
    }
    // Sorted weights pack the largest entries in the double bins and omit the smallest.
    const maxSecond=sq[n-1]+doubleCross;
    // Subtract the minimum possible squared mean of the m distance weights.
    const vnum=max(0n,M*maxSecond-(N*U-C)**2n);
    const rad=B*vnum;
    // Exact floor of sqrt(rad/M) provides a lower endpoint only. Round UP for a uniform real bound.
    const floorRoot=isqrt(rad/M),err=floorRoot+(floorRoot*floorRoot*M<rad?1n:0n);
    const vLo=max(theta*minimum+packed(small,ps),edge*U-upperGap-err);
    const vHi=min(N2*U-(theta*max(pc[n],noncentral)+packed(comp,pc)),edge*U-lowerGap+err);
    if(vLo<=0n||vHi<=0n)throw Error("nonpositive row bound");
    lo=lo===null?vLo:min(lo,vLo);hi=max(hi,vHi);
    const per=vLo/N2;
    inverseSum+=mult*((U*U+per-1n)/per);
   }
   t=max(t,max(c*lo/(U*N2),N*U*U/inverseSum));
   upper=min(upper,(hi+N2-1n)/N2);
   const next=t*U/upper;
   if(next<=theta)break;
   theta=next;
  }
  if(theta>=U)continue;
  const s=t*U*U/(upper*upper);
  if(s<weakest){weakest=s;worst={cell,t:String(t),upper:String(upper)};}
 }
 return {budget,squaredScaleMillionths:Number(weakest),worst};
}
function threshold(n,S){
 // 1.198 is larger than every archived natural upper endpoint in this panel.
 const d=256n*U*BigInt(n)**2n,rate=256n*BigInt(S)-U;
 for(let L=2n;;L+=2n){let x=L*rate,p=1n,q=1n;for(let k=8n;k>=1n;k--){p=p*x+k*d*q;q*=k*d;}
  if(1000n*p>1198n*q)return Number(L);}
}
function panel(n){
 const initial=2*Math.ceil(55*n*n/200),steps=[];
 let current=initial;
 for(let i=0;i<12;i++){const b=bound(n,current-2),e=threshold(n,b.squaredScaleMillionths);steps.push({...b,sufficientEnergy:e});
  if(e>=current)break;current=e;}
 return {n,initial,finalThreshold:current,steps};
}
module.exports={bound,threshold,panel};
if(require.main===module){const n=Number(process.argv[2]);console.log(JSON.stringify(panel(n),null,2));}
