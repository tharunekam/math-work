"use strict";
const assert = require("node:assert/strict");
const { primes, search } = require("./construct_upper_witnesses.cjs");

const upper = 11633946302454493379n;
const productBound = upper * (upper + 1n);
const firstProduct = count => primes.slice(0,count).reduce((a,p) => a * BigInt(p), 1n);
const largestSinglePrime = productBound / firstProduct(23);
assert.equal(largestSinglePrime, 506801n);
// Three factors above the score sieve or two above the trial division limit
// would already make the 24-prime support larger than m(m+1).
assert(firstProduct(21) * 1501n ** 3n > productBound);
assert(firstProduct(22) * 10001n ** 2n > productBound);

const first = primes.slice(0,16);
const rows = [];
function check(fixed) {
  const row = search({level:24, fixed, limit:upper, sieve:1500, largestSinglePrime});
  rows.push({fixed, ...row});
}
// If 53 is missing, at least fourteen among the first fifteen must occur.
// If 53 occurs, at most two of the first fifteen can be missing. Every pair
// of consecutive integers automatically includes 2 in its prime support.
for (let j=0;j<15;j++) check(first.slice(0,15).filter((_,i) => j !== i));
for (let j=2;j<15;j++) {
  for (let i=1;i<j;i++) check(first.filter((_,k) => k !== i && k !== j));
}
assert.equal(rows.length,106);
const result = {
  upper:String(upper), at_least_from_first_sixteen:14, threshold:24, fixed_prime_count:14,
  plans:rows.length,
  visited_with_overlaps:rows.reduce((x,r) => x+r.visited,0),
  detailed_with_overlaps:rows.reduce((x,r) => x+r.tested,0),
  hits:rows.filter(r => r.best), rows
};
console.log(JSON.stringify(result,null,2));
