"use strict";

// Independent verification by recomputing integer polynomial products from scratch.
function direct(profile,N) {
  const embedded=profile.d.map(()=>[1]);
  const counts=Array(N+1).fill(0);
  let witness=null;
  function coefficient(n) {
    let c=Array(n+1).fill(0);c[0]=1;
    for(let k=1;k<=9;k++){
      const m=profile.d[k-1], a=embedded[k-1];
      const next=[...c];
      for(let j=1;j*k<=n;j++){
        const s=a[j%m]*((k!==profile.positive && Math.floor(j/m)%2!==0)?-1:1);
        for(let z=k*j;z<=n;z++)next[z]+=s*c[z-k*j];
      }
      c=next;
    }
    return c[n];
  }
  function layer(n) {
    const free=[];
    for(let k=1;k<=9;k++)if(n%k===0 && n/k<profile.d[k-1])free.push(k);
    for(let mask=0;mask<2**free.length;mask++){
      free.forEach((k,i)=>{embedded[k-1][n/k]=(mask>>i&1)?-1:1;});
      if(Math.abs(coefficient(n))>1)continue;
      counts[n]++;
      if(n===N){if(!witness)witness=embedded.map((a,k)=>a.slice(0,Math.min(profile.d[k],1+Math.floor(n/(k+1)))));}
      else layer(n+1);
    }
  }
  layer(1);
  return {counts,witness};
}
module.exports={direct};
