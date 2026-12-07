'use strict';
// Independent verifier for the three clamped moving-window receipts.
// Each ordered pair of individual rank slots contributes two slope changes.
const fs = require('node:fs');

function check(condition, label) {
  if (!condition) throw Error(label);
}
function upperIndex(endpoints, x) {
  let lo=0, hi=endpoints.length-1;
  while(lo<hi) {
    const mid=Math.floor((lo+hi)/2);
    if(endpoints[mid]>=x) hi=mid; else lo=mid+1;
  }
  return lo;
}
function root6(x) {
  let lo=0n,hi=10000000000000001n;
  while(hi-lo>1n) {
    const mid=(lo+hi)/2n;
    if(mid**6n<=x)lo=mid;else hi=mid;
  }
  return lo;
}
function audit(r) {
  const n=r.n, N=BigInt(n), K=16n,H=4096n,d=BigInt(r.minDilation);
  const p=BigInt(r.priceNumerator),q=BigInt(r.priceDenominator);
  const bound=x=>(p*(x<K?K:x)**3n+q-1n)/q;
  const charges=[],positions=[];
  const cap=10n**16n;
  let blocks=0;
  for(let prev=0;prev<n;) {
    const endpoint=Math.min(n,Math.max(prev+1,Math.floor(601*prev/600)));
    const t=BigInt(endpoint);
    const x=cap**6n*25n**7n*(N-t)**12n/(t**7n*N**12n);
    const charge=x>=cap**6n?cap:root6(x);
    for(let j=prev;j<endpoint;j++){charges.push(charge);positions.push(Number(bound(t)));}
    blocks++;
    prev=endpoint;
  }
  const ends=[256];
  while(BigInt(ends.at(-1))<2n*bound(N)+H)ends.push(Number((601n*BigInt(ends.at(-1))+599n)/600n));
  const slope=ends.map(()=>0n),moment=ends.map(()=>0n);
  let squared=0n, rowMax=0n, weight=0n;
  for(let i=0;i<n;i++) {
    let row=0n;
    for(let j=0;j<n;j++) {
      const budget=charges[i]+charges[j];
      const v=BigInt(Math.floor(Math.sqrt(Number(budget/2n))));
      check(2n*v*v<=budget && 2n*(v+1n)**2n>budget,'pair weight');
      const left=positions[i]+positions[j],right=left+Number(H);
      check(Number.isSafeInteger(right),'physical coordinate');
      const l=upperIndex(ends,left),u=upperIndex(ends,right);
      slope[l]+=v; moment[l]+=v*BigInt(left);
      slope[u]-=v; moment[u]-=v*BigInt(right);
      row+=v*v;weight+=v;
    }
    squared+=row;if(row>rowMax)rowMax=row;
  }
  let slopeSum=0n,momentSum=0n,prevMass=0n,prevEnd=0n;
  const pools=[];
  for(let k=0;k<ends.length;k++) {
    slopeSum+=slope[k];momentSum+=moment[k];
    const end=BigInt(ends[k]),cum=end*slopeSum-momentSum;
    let mass=cum-prevMass,width=end-prevEnd;
    check(mass>=0n && width>0n,'cumulative mass');
    while(pools.length) {
      const last=pools.at(-1);
      if(last[0]*width>=mass*last[1]) break;
      pools.pop();mass+=last[0];width+=last[1];
    }
    pools.push([mass,width]);
    prevMass=cum;prevEnd=end;
  }
  const lower=pools.reduce((s,[v,w])=>s+v*v/w,0n);
  const total=charges.reduce((s,c)=>s+c,0n);
  const gapNum=4n*(H+bound(K)),gapDen=H*(K*d-1n);
  const excess=4n*rowMax>2n*total?4n*rowMax-2n*total:0n;
  const den=d*d*H*gapDen,upper=2n*total*den+2n*squared*gapDen+excess*gapNum*d*d*H;
  const b=BigInt(r.runDivisor),C=BigInt(r.windowFactor);
  check(BigInt(r.minRank)===K*d && q*(b+1n)**3n<=p*b**3n,'price guard');
  check(N*(K*d+K-1n)*(b+1n)<=K*C*K*d*b,'endpoint guard');
  check(lower*den>H*H*upper,'separation');
  const checks={rankBlocks:blocks,physicalBuckets:ends.length,pools:pools.length,pairCount:N*N,
    assignedMass:prevMass,vertexCharge:total,rowNorm:rowMax,squaredWeightSum:squared,
    lowerTimesHSquared:lower,oldGapNumerator:gapNum,oldGapDenominator:gapDen,
    upperNumerator:upper,upperDenominator:den,marginPPM:(lower*den-H*H*upper)*1000000n/(H*H*upper)};
  for(const [field,value] of Object.entries(checks))check(String(value)===String(r[field]),field);
  check(slopeSum===0n && prevMass===H*weight && r.strict,'complete allocation');
  return {n,minRank:r.minRank,individualPairs:String(N*N),marginPPM:r.marginPPM};
}
const cases=JSON.parse(fs.readFileSync(__dirname+'/receipts/clamped-cubic-windows.json','utf8'));
check(cases.length===3,'expected three cases');
check(51n*(2000n*4097n)**3n<=50n*2000000n*(16n*4096n)**3n,'physical counting window');
console.log(JSON.stringify(cases.map(audit),null,2));
