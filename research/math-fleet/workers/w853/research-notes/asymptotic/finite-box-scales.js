"use strict";
const unit=1000000n;
function prefix(values){
  const sums=[0n];
  for(const v of values)sums.push(sums[sums.length-1]+BigInt(v));
  return sums;
}
function orderPanel(n,row){
  const N=BigInt(n),n2=N*N,n3=n2*N;
  const a=Array.from({length:n},(_,i)=>BigInt(Math.ceil(i/2)));
  const b=Array.from({length:n},(_,i)=>i===n-1?N:BigInt(1+Math.floor(i/2)));
  const site=Array.from({length:n},(_,i)=>((i*(i+1)+(n-i)*(n-i-1))/2)).sort((u,v)=>u-v).map(BigInt);
  const pa=prefix(a),pb=prefix(b),ps=prefix(site);
  let weakest=unit*2n,worst=null;
  for(let cell=200;cell<800;cell++){
    const c=BigInt(cell)*unit/200n,cap=BigInt(cell+1)*unit/200n;
    let floor=0n,t=0n,U=unit;
    for(let iter=0;iter<24;iter++){
      if(floor>=unit)break;
      const K=cap-floor,R=N*(unit-floor),m=R/K,r=R%K,j=Number(m);
      function packed(values,sums){return K*sums[j]+(r?r*values[j]:0n);}
      const rowMin=floor*pa[n]+packed(a,pa);
      const complement=floor*pb[n]+packed(b,pb);
      const rowT=c*rowMin/(unit*n2);
      const pairR=K*K*(m*m*m-m)/3n+K*r*m*(m+1n);
      const pairNum=floor*floor*ps[n]+2n*floor*packed(site,ps)+pairR;
      const pairT=pairNum/(unit*n3);
      t=t>rowT?t:rowT;t=t>pairT?t:pairT;
      const candidateU=unit-complement/n2;
      U=U<candidateU?U:candidateU;
      const next=t*unit/U;
      if(next<=floor)break;
      floor=next;
    }
    if(floor>=unit)continue;
    const scaledSquared=t*unit*unit/(U*U);
    if(scaledSquared<weakest){weakest=scaledSquared;worst={cell,t:String(t),U:String(U)};}
  }
  if(weakest<=unit*25n/64n)throw Error("prior bound lost at "+n);
  let threshold=null;
  const den=256n*unit*n2,rate=256n*weakest-unit;
  const ceiling=BigInt(row.normalizedUpper),units=BigInt(row.units);
  for(let energy=2n;energy<n2;energy+=2n){
    // Eighth partial sum of exp(energy*rate/den), evaluated over 8! den^8.
    const x=energy*rate;let h=1n,dp=1n;
    for(let k=8n;k>=1n;k--){h=h*x+k*den*dp;dp*=k*den;}
    if(units*h>ceiling*dp){threshold=Number(energy);break;}
  }
  return {n,squaredScaleMillionths:Number(weakest),worstCell:worst,energyThreshold:threshold};
}
module.exports={orderPanel};
if(require.main===module){
  const table=require("../../arithmetic/natural-normalized-21-169.json");
  console.log(JSON.stringify({comparison:"permutation versus natural path permanent",source:"exact box-constrained mean-distance minimum and sorted row envelopes",units:String(unit),rows:table.rows.filter(r=>r.order>=21&&r.order<=57).map(r=>orderPanel(r.order,r)),originalRootVerdict:null},null,2));
}
