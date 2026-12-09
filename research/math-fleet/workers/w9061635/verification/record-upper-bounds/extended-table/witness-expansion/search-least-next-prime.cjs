"use strict";

const {findHigher,makePrimeFamilyIndex,primesThrough} = require("../enumerate-witnesses.cjs");
const {verifyWitness} = require("./verify-witness.cjs");

function searchAtNextPrime(prime, upper, start = 0, stop = Infinity) {
  const primes = primesThrough(12000);
  const position = primes.indexOf(prime);
  const bound = BigInt(upper);
  if (position < 25 || bound < 0n || !Number.isSafeInteger(start) || start < 0 || stop < start) {
    throw new Error("invalid least-next-prime search parameters");
  }
  const familyIndex = makePrimeFamilyIndex(primes.slice(0,25),21,[2]);
  const end = Math.min(stop,familyIndex.total);
  const excluded = primes.slice(25,position);
  const completion = primes.slice(position+1,position+10)
    .reduce((product,p) => product * BigInt(p),1n);
  if (primes.slice(position+1,position+10).length !== 9) throw new Error("insufficient completion primes");
  const cap = bound > 1n ? (bound-1n)*bound : 0n;
  const selected = [], pruned = [];
  for (let index = start; index < end; index++) {
    const product = familyIndex.at(index).reduce((value,p) => value * BigInt(p),BigInt(prime));
    if (product * completion <= cap) selected.push(index);
    else pruned.push(index);
  }
  const result = findHigher(31,position+1,22,String(bound),0,Infinity,[2,prime],selected,excluded);
  const verified = result.best ? verifyWitness(result.best,31) : null;
  return {...result,least_prime_above_97:prime,catalog_start:start,catalog_stop:end,
    catalog_total:familyIndex.total,necessary_completion_product:String(completion),
    exclusive_pronic_cap:String(cap),product_pruned_indices:pruned,verified_witness:verified,
    before:String(bound),after:result.best?.m ?? String(bound),native_lean_verdict:null};
}

if (require.main === module) {
  const [prime,upper,start="0",stop] = process.argv.slice(2);
  console.log(JSON.stringify(searchAtNextPrime(Number(prime),upper,Number(start),stop===undefined?Infinity:Number(stop)),null,2));
}
module.exports = {searchAtNextPrime};
