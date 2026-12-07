"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {scanUnknownRootPair}=require("../replay-wide-rank-five.cjs");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const full=process.argv.includes("--full"),manifest=read("coverage.json"),totals=[];
const expected={4:[52,53],16:[50,51],64:[48,49]};
for(const [key,bounds] of Object.entries(expected)){
 const j=Number(key);let last=1n<<BigInt(bounds[0]),parameters=0,divisions=0,previousK=null;
 for(const x of manifest.ranges.filter(x=>x.j===j)){
   const file="segment-"+String(x.index).padStart(2,"0")+".json";
   const {index,...row}=read(file);
   assert.equal(index,x.index);assert.equal(j,row.multiplier);
   assert.ok(Number.isSafeInteger(row.low));assert.ok(Number.isSafeInteger(row.high)||row.high===2**53);
   assert.equal(row.low,x.low);assert.equal(row.high,x.high);
   assert.equal(BigInt(row.low),last+1n);last=BigInt(row.high);
   const lo=(BigInt(row.low)-13313n+39935n)/39936n,hi=(last-13313n)/39936n;
   if(previousK!==null)assert.equal(lo,previousK+1n);
   previousK=hi;assert.equal(BigInt(row.firstK),lo);assert.equal(BigInt(row.lastK),hi);
   assert.equal(BigInt(row.count),hi-lo+1n);
   assert.equal(row.smallPrimePreSieve,50000);assert.deepEqual(row.divisors,[]);
   if(full)assert.deepEqual(scanUnknownRootPair(j,row.low,row.high,50000),row);
   parameters+=row.count;divisions+=row.survivors;
 }
 assert.equal(last,1n<<BigInt(bounds[1]));
 totals.push({j,lowerExclusive:String(1n<<BigInt(bounds[0])),upperInclusive:String(last),parameters,divisions});
}
assert.deepEqual(totals,read("result.json").newRanges);
for(const t of totals)console.log(JSON.stringify(t));
