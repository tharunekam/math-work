"use strict";
function audit(a) {
  const n=a.length, par=[[],[]];a.forEach((v,i)=>par[i%2].push(v));
  const pos=[];
  for(let j=0;j<n;j++)for(let k=0;k<j;k++)pos.push(a[j]-a[k]);
  if(new Set(pos).size!==pos.length)throw Error("native differences are not unique");
  const gs=pos.sort((x,y)=>x-y);let gi=0,ai=0,sw=0,minSlack=Infinity;
  for(let H=1;H<=a[n-1];H++){
    while(gi<gs.length&&gs[gi]<=H)gi++;
    while(ai<n&&a[ai]<=H)ai++;
    const slack=2*(2*H+1)-gi*Math.max(0,ai-1);
    if(slack<0)throw Error("low-anchor inequality failed");
    if(ai>=2){sw++;minSlack=Math.min(slack,minSlack);}
  }
  const A=par[0],B=par[1], sets=[new Set(),new Set(),new Set()], phys=new Set();
  let words=0;
  for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)
  for(let k=0;k<B.length;k++)for(let l=k;l<B.length;l++){
    let vs=[A[i],A[j],B[k],B[l]],raw=vs.reduce((s,v)=>s+v,0);phys.add(raw);words++;
    for(let deg=2;deg<=4;deg++){
      const p=vs.reduce((s,v)=>s+BigInt(v)**BigInt(deg),0n);
      sets[deg-2].add(raw+":"+p);
    }
  }
  return {rank:n,balancedWords:words,physicalLabels:phys.size,markedLabelsForPowers2to4:sets.map(x=>x.size),
    testedNonvacuousNativeGapHBounds:sw,minimumIntegralSlack:minSlack};
}
if(typeof require!=="undefined"&&require.main===module){
 const data=require("./receipts/physical-four-relation-lattices.json");
 console.log(JSON.stringify(data.cases.map(r=>audit(r.row)),null,2));
}
