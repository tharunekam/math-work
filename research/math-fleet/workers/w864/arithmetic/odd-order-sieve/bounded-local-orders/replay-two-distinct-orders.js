"use strict";
const fs=require("node:fs");
function replay(receipt) {
  let comparisons=0;
  const totals=[];
  for(const row of receipt.cases) {
    const C=BigInt(row.boundedCofactor),target=2n*C-1n,ds=new Set();
    for(let x=1n;x*x<=target;x++){
      comparisons++;
      if(target%x===0n)for(const d of [x,target/x])if(d>235n&&d%2n&&d%3n)ds.add(d);
    }
    const sorted=[...ds].sort((a,b)=>a<b?-1:1).map(String);
    if(JSON.stringify(sorted)!==JSON.stringify(row.onlyPossibleLargerProperOrders))throw Error("divisors of "+target);
    totals.push(...sorted);
  }
  return {trialDivisorsChecked:comparisons,possibleLargestProperOrders:totals.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1),originalRootVerdict:null};
}
module.exports={replay};
if(require.main===module) console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(__dirname+"/two-distinct-proper-orders.json","utf8"))),null,2));
