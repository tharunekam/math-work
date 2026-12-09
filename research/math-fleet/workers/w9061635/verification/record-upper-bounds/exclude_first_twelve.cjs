"use strict";
const assert = require("node:assert/strict");
const { primes, search } = require("./construct_upper_witnesses.cjs");
const fixed = primes.slice(0,12);
const cap = 11633946302454493379n;
const bound = cap * (cap+1n);
const primorial = n => primes.slice(0,n).reduce((a,p) => a * BigInt(p),1n);
assert(primorial(21)*1501n**3n > bound);
assert(primorial(22)*10001n**2n > bound);
assert.equal(bound/primorial(23),506801n);
const chunks = [];
for (let firstClass=0;firstClass<4096;firstClass+=512) {
  const afterClass = firstClass+512;
  const result = search({fixed,level:24,limit:cap,sieve:1500,largestSinglePrime:506801n,firstClass,afterClass});
  chunks.push({firstClass,afterClass,visited:result.visited,tested:result.tested,best:result.best});
}
const result = {fixed,upper:String(cap),level:24,crt_classes:2**fixed.length,chunks,
  visited:chunks.reduce((a,c) => a+c.visited,0),detailed:chunks.reduce((a,c) => a+c.tested,0),
  hits:chunks.filter(c => c.best)};
console.log(JSON.stringify(result,null,2));
