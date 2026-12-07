"use strict";
const {generate,makeIndex}=require("./union.cjs");
function injectedControls(rows){
 const ps=[193,43,61,67,73,79,97,103,109,127,139,151,157,163,181,199,211,223,229],covered=new Set(),pairs=[],representatives=[];
 for(const p of ps){
 const r=rows.find(z=>z[3]%BigInt(p)===0n);if(!r)throw Error("prime lacks nonunit-denominator test row "+p);
 const k=r.join(",");if(!covered.has(k)){covered.add(k);pairs.push(r,r);representatives.push(k)}
 }
 const test=makeIndex(pairs);const result=test.search(0,pairs.length);
 if(result.counts.full!==2*representatives.length||result.counts.nine)throw Error("injected controls failed");
 return {primes:ps,representatives,result};
}

console.log(JSON.stringify(injectedControls(generate().rows)));
