"use strict";
const unit=1000000n;
function prefix(values){
  const sums=[0n];
  for(const v of values)sums.push(sums[sums.length-1]+BigInt(v));
  return sums;
}
function orderPanel(n,row,budget,mode){
  const N=BigInt(n),n2=N*N,n3=n2*N;
  const a=Array.from({length:n},(_,i)=>BigInt(Math.ceil(i/2)));
  const b=Array.from({length:n},(_,i)=>i===n-1?N:BigInt(1+Math.floor(i/2)));
  const site=Array.from({length:n},(_,i)=>((i*(i+1)+(n-i)*(n-i-1))/2)).sort((u,v)=>u-v).map(BigInt);
  const pa=prefix(a),pb=prefix(b),ps=prefix(site);
  const m=n-1,edge=n*(n-1)/2;
  let extra=0;
  for(let h=1;h<=Math.floor(m/2);h++){
    let root=0;while((root+1)*(root+1)<=2*h*budget)root++;
    extra=Math.max(extra,root-h*(m-h));
  }
  const positions=Array.from({length:Math.floor(m/2)+1},(_,h)=>{
    let rms=0;while((rms+1)*(rms+1)<=2*h*budget)rms++;
    const minSum=edge-h*(m-h),maxSum=minSum+rms;
    // Two copies of each smallest label up to h, then singletons.
    const positive=[];
    for(let d=1;d<=m-h;d++){positive.push(BigInt(d));if(d<=h)positive.push(BigInt(d));}
    const low=[0n,...positive],comp=[...positive,N];
    return {h,minSum:BigInt(minSum),complement:BigInt(Math.max(n*n-maxSum,Number(prefix(comp)[n]))),low,comp,lo:prefix(low),co:prefix(comp),multiplicity:2*h+1===n?1n:2n};
  });
  let weakest=unit*2n,worst=null;
  for(let cell=200;cell<800;cell++){
    const c=BigInt(cell)*unit/200n,cap=BigInt(cell+1)*unit/200n;
    let floor=0n,t=0n,U=unit;
    for(let iter=0;iter<24;iter++){
      if(floor>=unit)break;
      const K=cap-floor,R=N*(unit-floor),m=R/K,r=R%K,j=Number(m);
      function packed(values,sums){return K*sums[j]+(r?r*values[j]:0n);}
      let rowMin=null,complement=null,inverseSum=0n;
      if(mode==="common"){
        rowMin=floor*pa[n]+packed(a,pa);
        complement=floor*(n2-BigInt(edge+extra))+packed(b,pb);
      }else for(const z of positions){
        const lower=floor*z.minSum+packed(z.low,z.lo),lowerComplement=floor*z.complement+packed(z.comp,z.co);
        if(rowMin===null||lower<rowMin)rowMin=lower;
        if(complement===null||lowerComplement<complement)complement=lowerComplement;
        const lowerUnits=lower/n2;
        if(lowerUnits<=0n)throw Error("nonpositive harmonic floor");
        inverseSum+=z.multiplicity*((unit*unit+lowerUnits-1n)/lowerUnits);
      }
      const harmonic=inverseSum?N*unit*unit/inverseSum:0n;
      t=t>harmonic?t:harmonic;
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
  return {n,squaredScaleMillionths:Number(weakest),worstCell:worst,energyUpperUsed:budget,uniformMaximumRowSum:edge+extra,energyThreshold:threshold};
}
module.exports={orderPanel};
if(require.main===module){
  const table=require("../../arithmetic/natural-normalized-21-169.json");
  const mode=process.argv[2];
  if(!["common","position"].includes(mode))throw Error("use common or position");
  const old=mode==="common"?require("./finite-box-scales.json"):require("./energy-row-scales.json");
  console.log(JSON.stringify({comparison:"permutation versus natural path permanent",source:mode==="common"?"energy-conditioned row sums with equal-sum endpoint cancellation":"position-dependent row and harmonic bounds under an energy ceiling",units:String(unit),rows:table.rows.filter(r=>r.order>=21&&r.order<=57).map(r=>orderPanel(r.order,r,old.rows.find(v=>v.n===r.order).energyThreshold-2,mode)),originalRootVerdict:null},null,2));
}
