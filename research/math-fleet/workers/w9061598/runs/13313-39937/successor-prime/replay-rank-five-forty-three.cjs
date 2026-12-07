"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
const current=read("rank-five-2p56-pairs/coverage.json"),prior=read("rank-five-2p55-pairs/result.json"),cut=read("rank-five-2p56-pairs/row-88-cut.json"),closed=read("rank-five-21-spare/result.json"),named=read("rank-five-all-named-seventeens.json"),expected=read("rank-five-forty-three-receipt.json");
assert.equal(named.pool.fullRows,18281);assert.equal(closed.exactNamedSixteenCases,21);assert.equal(closed.maximumDyadicValuation,3180);
assert.deepEqual(prior.named15WithPotentialUnnamed16,[88]);assert.equal(cut.prefixIndex,88);assert.ok(BigInt(cut.maximalTail)<BigInt(cut.forcedDeficit));
const rows={};for(const i of cut.necessarySegments)rows[i]=read("rank-five-2p56-pairs/segment-"+String(i).padStart(2,"0")+".json");
function verifyFinishingPairs(manifest,prior,cut,rows,full){
 const target=BigInt(cut.lowPrimeStrictUpperBound),out=[];
 for(const j of full?[4,16,64]:[4,16]){
  const start=BigInt(prior.newRanges.find(x=>x.j===j).upperInclusive);
  let last=start,k=(start-13313n)/39936n+1n,count=0,divisions=0;
  const ranges=manifest.ranges.filter(v=>v.j===j&&(full||cut.necessarySegments.includes(v.index)));
  for(const x of ranges){
   const y=rows[x.index];if(!y||y.index!==x.index||y.multiplier!==j||x.low!==y.low||x.high!==y.high||BigInt(y.low)!==last+1n)throw Error("gap "+x.index);
   last=BigInt(y.high);const first=(BigInt(y.low)-13313n+39935n)/39936n,hi=(last-13313n)/39936n;
   if(first!==k||BigInt(y.firstK)!==first||BigInt(y.lastK)!==hi||BigInt(y.count)!==hi-first+1n||y.smallPrimePreSieve!==50000||!Number.isSafeInteger(y.survivors)||y.survivors<0||y.survivors>y.count)throw Error("bad endpoint "+x.index);
   if(y.divisors.length)throw Error("ACTUAL_DIVISOR "+JSON.stringify(y.divisors));k=hi+1n;count+=y.count;divisions+=y.survivors;
  }
  if(full){if(last!==2n*start)throw Error("incomplete full range "+j)}else if(BigInt(j)*(last+1n)-1n<target)throw Error("uncovered end "+j);
  out.push({j,lowerExclusive:String(start),upperInclusive:String(last),parameters:count,divisions});
 }
 return {ranges:out,parameters:out.reduce((a,r)=>a+r.parameters,0),divisions:out.reduce((a,r)=>a+r.divisions,0),divisors:[]};
}
assert.deepEqual(verifyFinishingPairs(current,prior,cut,rows,false),expected.finishingPairs);
assert.equal(expected.excludedSupport,41);assert.equal(expected.minimumSupport,43);
console.log("All exceptional rank-five supports have at least 43 distinct prime divisors.");
