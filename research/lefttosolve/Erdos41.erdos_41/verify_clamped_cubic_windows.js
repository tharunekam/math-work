'use strict';
const {buildModel}=require('./verify_adaptive_unit_horizon.js');

function checkWindow(n, priceNumerator, priceDenominator, minDilation, runDivisor, windowFactor) {
  const K=16n, H=4096n, p=BigInt(priceNumerator), q=BigInt(priceDenominator);
  const d=BigInt(minDilation), b=BigInt(runDivisor), minimum=K*d;
  const physicalCap=r=>(p*(r>K?r:K)**3n+q-1n)/q;
  const model=buildModel({n,M:25,radius:16,grid:600,rowLimit:100,alphaNumer:7,alphaDenom:6,
                          tailPower:2,beta:2,physicalCap});
  const {ranks,rowEnergy,total,lower,pairs,sumMass,buckets,pools}=model;
  const R=rowEnergy.reduce((x,y)=>x>y?x:y,0n);
  const Z=rowEnergy.reduce((s,x,i)=>s+x*BigInt(ranks[i].c),0n);
  const excess=4n*R>2n*total?4n*R-2n*total:0n;
  // The upper bound here is on E/d, and the lower bound is on H^2 E/d.
  const anchorCap=physicalCap(K), gapNum=4n*(H+anchorCap), gapDen=H*(K*d-1n);
  const den=d*d*H*gapDen;
  const upper=2n*total*den+2n*Z*gapDen+excess*gapNum*d*d*H;
  const lhs=lower*den, rhs=H*H*upper;
  if(lhs<=rhs)throw Error('energy comparison failed');
  if(q*(b+1n)**3n>p*b**3n)throw Error('run growth exceeds the price');
  if(BigInt(n)*(minimum+K-1n)*(b+1n)>BigInt(windowFactor)*K*minimum*b)
    throw Error('run extends beyond the moving window');
  return {n,baseRank:K,priceNumerator,priceDenominator,minDilation,minRank:minimum,
          runDivisor,windowFactor,H,anchorCap,rankBlocks:ranks.length,physicalBuckets:buckets,
          pools,pairCount:pairs,assignedMass:sumMass,vertexCharge:total,rowNorm:R,
          squaredWeightSum:Z,oldGapNumerator:gapNum,oldGapDenominator:gapDen,
          lowerTimesHSquared:lower,upperNumerator:upper,upperDenominator:den,
          strict:lhs>rhs,marginPPM:(lhs-rhs)*1000000n/rhs};
}

const results=[checkWindow(1760,1001,1000,1024,3001,111),
               checkWindow(2000,101,100,1024,301,126),
               checkWindow(2000,51,50,4096,151,126)];
console.log(JSON.stringify(results,(_key,x)=>typeof x==='bigint'?String(x):x,2));
