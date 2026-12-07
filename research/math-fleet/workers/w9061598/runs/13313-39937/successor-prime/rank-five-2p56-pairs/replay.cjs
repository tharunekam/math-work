"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {scanPairBig}=require("./scan.cjs");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const plan=read("coverage.json"),prev=read("../rank-five-2p55-pairs/result.json");
const oldFloor=read("../full-residual-progressions/floor-2p49.json");
assert.equal(BigInt(oldFloor.upperInclusive),1n<<49n);
assert.deepEqual(prev.named15WithPotentialUnnamed16,[88]);
const cut=read("../rank-five-sixteen-low.json").rankFiveSixteenCuts[88];
assert.equal(cut.i,88);assert.equal(cut.cut,56);
assert.deepEqual(plan.ranges.map(x=>x.index),Array.from({length:64},(_,i)=>i));
const totals=[];
for(const [j,exp] of [[4,54],[16,52],[64,50]]){
 const before=prev.newRanges.find(x=>x.j===j),end=1n<<BigInt(exp);
 let last=BigInt(before.upperInclusive),next=(last-13313n)/39936n+1n,parameters=0,divisions=0;
 assert.equal(last*2n,end);
 for(const r of plan.ranges.filter(x=>x.j===j)){
   const file="segment-"+String(r.index).padStart(2,"0")+".json";
   const {index,...row}=read(file);
   assert.equal(index,r.index);assert.equal(row.multiplier,j);
   assert.equal(row.low,r.low);assert.equal(row.high,r.high);
   assert.equal(BigInt(row.low),last+1n);last=BigInt(row.high);
   const lo=(BigInt(row.low)-13313n+39935n)/39936n,hi=(last-13313n)/39936n;
   assert.equal(lo,next);next=hi+1n;assert.equal(BigInt(row.firstK),lo);assert.equal(BigInt(row.lastK),hi);
   assert.equal(BigInt(row.count),hi-lo+1n);assert.equal(row.smallPrimePreSieve,50000);
   assert.ok(Number.isSafeInteger(row.survivors)&&row.survivors>=0&&row.survivors<=row.count);
   assert.deepEqual(row.divisors,[]);
   if(process.argv.includes("--full"))assert.deepEqual(scanPairBig(j,r.low,r.high,50000),row);
   parameters+=row.count;divisions+=row.survivors;
 }
 assert.equal(last,end);totals.push({j,lowerExclusive:before.upperInclusive,upperInclusive:String(end),parameters,divisions});
}
const result={ranges:totals,parameters:totals.reduce((a,r)=>a+r.parameters,0),divisions:totals.reduce((a,r)=>a+r.divisions,0),divisors:[]};
if(!process.argv.includes("--print"))assert.deepEqual(result,read("result.json"));
console.log(JSON.stringify(result,null,2));
