// Node 18+. Exact finite check of the integer target-avoidance alteration.
"use strict";
function insist(x,m){if(!x)throw Error(m);}
function family(A){
  const rows=[];
  for(let i=0;i<A.length;++i)for(let j=0;j<=i;++j){
    for(let l=0;l<=j;++l)rows.push({t:A[i]+A[j]+A[l],sites:(1<<i)|(1<<j)|(1<<l),last:i});
    for(let l=0;l<A.length;++l)if(l!==i&&l!==j)
      rows.push({t:A[i]+A[j]-A[l],sites:(1<<i)|(1<<j)|(1<<l),last:Math.max(i,l)});
  }
  return rows;
}
function run(){
  const A=[1,3,4,6,9,14,19,24,28], n=A.length, all=family(A);
  const targets=[[-3,0,1,8,27,64],[-12,2,7,12,17],[-20,-5,3,10,19],
    [4,5,6,7,8,9,10,11,12],[13,26,39,52,65],[-7],[1000],[]];
  let inputs=0,charged=0,removedTotal=0,cutoffs=0,signedNegative=0;
  for(const T of targets)for(let mask=0;mask<1<<n;++mask){
    const blocked=all.filter(r=>T.includes(r.t)&&(r.sites&mask)===r.sites);
    let erased=0;for(const r of blocked){erased|=1<<r.last;if(r.t<0)++signedNegative;}
    const out=mask&~erased;
    insist(all.every(r=>!T.includes(r.t)||(r.sites&out)!==r.sites),"target survives");
    for(let j=0;j<n;++j){
      const prefix=(1<<(j+1))-1, smallRemoved=erased&prefix;
      let k=0;for(let m=smallRemoved;m;m&=m-1)++k;
      const total=blocked.filter(r=>Math.abs(r.t)<=3*A[j]).length;
      insist(k<=total,"prefix charge");
      ++cutoffs;
    }
    ++inputs;charged+=blocked.length;for(let m=erased;m;m&=m-1)++removedTotal;
  }
  return {sampleAndTargetPairs:inputs,prefixBounds:cutoffs,chargedTargetRepresentations:charged,
    actualDeletedSites:removedTotal,negativeSignedCases:signedNegative};
}
console.log(JSON.stringify(run(),null,2));