// Exhaustive exact checks of the distinct-prime Palm identity in a finite Euler product.
'use strict';
const assert=require('node:assert/strict');
const pp=[2,3,5,7,11,13,17,19,23,29,31].map(BigInt);
const mid=[2,3,4,5,6,7]; // indices of actual primes 5 through 19
const den=pp.reduce((a,b)=>a*b,1n);
function choose(n,k){let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return k>n?0n:v;}
const rows=[];
for(let mask=0;mask<(1<<pp.length);mask++){
 let numer=1n,d=1n,w=1n,count=0;
 for(let i=0;i<pp.length;i++){const p=pp[i];if(mask&(1<<i)){d*=p;numer*=p-1n;if(mid.includes(i))count++;}else w*=p-1n;}
 rows.push({mask,numer,d,w,count});
}
assert.equal(rows.reduce((s,r)=>s+r.w,0n),den);
let cases=0,nonempty=0,forcedTuples=0;
for(const [a,b]of [[1n,4n],[2n,5n],[1n,2n],[3n,5n],[3n,4n]])for(const H of [32n,128n,512n,2048n]){
 const hits=rows.filter(r=>r.numer*b*H>r.d*(a*H+b)&&r.numer*b*H<r.d*(a*H+2n*b));
 for(let k=1;k<=4;k++){
  const joint=hits.reduce((s,r)=>s+r.w*choose(r.count,k),0n);
  const mean=rows.reduce((s,r)=>s+r.w*choose(r.count,k),0n);
  let actualPalm=0n,expected=0n;
  for(let bits=0;bits<(1<<mid.length);bits++){
   let used=0,mask=0,div=1n;
   for(let j=0;j<mid.length;j++)if(bits&(1<<j)){used++;mask+=1<<mid[j];div*=pp[mid[j]];}
   if(used!==k)continue;forcedTuples++;expected+=den/div;
   for(const r of hits)if((r.mask&mask)===mask)actualPalm+=r.w;
  }
  assert.equal(joint,actualPalm);assert.equal(mean,expected);
  for(let cutoff=0;cutoff<=mid.length;cutoff++){
   const high=hits.reduce((s,r)=>s+(r.count>=cutoff?r.w:0n),0n);
   assert.ok(high*choose(cutoff,k)<=joint);
  }
  cases++;if(joint)nonempty++;
 }
}
console.log(JSON.stringify({primeCount:pp.length,masks:rows.length,windowOrders:cases,nonemptyMoments:nonempty,forcedTupleChecks:forcedTuples,integerDenominator:den.toString(),entropyGap:Number((1.4*Math.log(1.4)-.4).toFixed(12)),rankCoefficient:Number((.98/Math.log(2)).toFixed(12))}));
