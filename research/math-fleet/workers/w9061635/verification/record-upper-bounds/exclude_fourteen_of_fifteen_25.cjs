"use strict";
const assert = require("node:assert/strict");
const {primes,search} = require("./construct_upper_witnesses.cjs");
const upper = 63802619805897502529n, bound = upper*(upper+1n);
const prod=n=>primes.slice(0,n).reduce((a,p)=>a*BigInt(p),1n);
const largestSinglePrime=bound/prod(24);
assert.equal(largestSinglePrime,171265n);
assert(prod(22)*1501n**3n>bound && prod(23)*10001n**2n>bound);
const first=primes.slice(0,15);
const rows=first.map(missing=>{
 const fixed=first.filter(p=>p!==missing);
 return {fixed,...search({fixed,level:25,limit:upper,sieve:1500,largestSinglePrime})};
});
console.log(JSON.stringify({upper:String(upper),rows,visited:rows.reduce((a,r)=>a+r.visited,0),
  detailed:rows.reduce((a,r)=>a+r.tested,0),hits:rows.filter(r=>r.best)},null,2));
