"use strict";
// A floating-point simplex proposes nonnegative dual weights. We round the
// entries to integers and repair every resource capacity before pricing them.
function packResources(n, offers, S) {
  if(!n||!offers.length)return null;
  const m=offers.length,last=n+m,tab=Array.from({length:n+1},()=>new Float64Array(last+1));
  const basic=Array.from({length:n},(_,i)=>m+i),obj=tab[n];
  for(let i=0;i<n;i++){tab[i][basic[i]]=1;tab[i][last]=1}
  const scale=Math.max(...offers.map(t=>Number(t.weight)),1);
  for(let j=0;j<m;j++){obj[j]=-Number(offers[j].weight)/scale;for(const i of offers[j].indices)tab[i][j]=1}
  for(let it=0;it<500;it++){
    let entering=-1;
    for(let j=0;j<last;j++)if(obj[j]<-1e-13){entering=j;break}
    if(entering<0)break;
    let leave=-1,ratio=Infinity;
    for(let i=0;i<n;i++){const coef=tab[i][entering];if(coef<=1e-13)continue;
      const r=tab[i][last]/coef;
      if(r<ratio-1e-12||(Math.abs(r-ratio)<=1e-12&&(leave<0||basic[i]<basic[leave]))){ratio=r;leave=i}}
    if(leave<0)return null;
    const p=tab[leave][entering];for(let j=0;j<=last;j++)tab[leave][j]/=p;
    for(let i=0;i<=n;i++)if(i!==leave){const z=tab[i][entering];if(Math.abs(z)>1e-16)for(let j=0;j<=last;j++)tab[i][j]-=z*tab[leave][j]}
    basic[leave]=entering;
  }
  const den=1n<<40n, chosen=[];
  for(let i=0;i<n;i++)if(basic[i]<m){const weight=tab[i][last];if(weight>1e-13)chosen.push({...offers[basic[i]],shares:BigInt(Math.floor(Math.min(1,weight)*Number(den)))})}
  for(let i=0;i<n;i++){
    const used=chosen.filter(t=>t.indices.includes(i));
    let overflow=used.reduce((a,t)=>a+t.shares,0n)-den;
    for(const t of used)if(overflow>0n){const take=overflow<t.shares?overflow:t.shares;t.shares-=take;overflow-=take}
    if(used.reduce((a,t)=>a+t.shares,0n)>den)throw Error('Invalid capacity');
  }
  const take=chosen.filter(t=>t.shares>0n);
  const lower=take.reduce((a,t)=>a+(2n*S/(t.q-1n))*t.shares,0n)/den;
  return {lower,den,take};
}
module.exports={packResources};