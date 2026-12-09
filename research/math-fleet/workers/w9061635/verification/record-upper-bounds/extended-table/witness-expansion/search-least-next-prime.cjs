"use strict";

const {findHigher,makePrimeFamilyIndex,primesThrough} = require("../enumerate-witnesses.cjs");
const {verifyWitness} = require("./verify-witness.cjs");

function searchPrefixExtension(level, basePrimeCount, baseSelectedCount, extraPrimes,
    upper, start = 0, stop = Infinity, explicitIndices, closedThroughPrime) {
  const primes = primesThrough(12000);
  const extras = [...extraPrimes].sort((left,right) => left-right);
  const bound = BigInt(upper);
  const closedPosition = closedThroughPrime === undefined
    ? basePrimeCount-1 : primes.indexOf(closedThroughPrime);
  if (!Number.isSafeInteger(level) || level < 1 ||
      !Number.isSafeInteger(basePrimeCount) || basePrimeCount < 1 || basePrimeCount > primes.length ||
      !Number.isSafeInteger(baseSelectedCount) || baseSelectedCount < 1 || baseSelectedCount > basePrimeCount ||
      new Set(extras).size !== extras.length ||
      extras.some(prime => primes.indexOf(prime) < basePrimeCount) ||
      closedPosition < basePrimeCount-1 ||
      bound < 0n || !Number.isSafeInteger(start) || start < 0 || stop < start) {
    throw new Error("invalid prescribed-prefix search parameters");
  }
  const position = Math.max(closedPosition,
    extras.length ? primes.indexOf(extras[extras.length-1]) : basePrimeCount-1);
  const fixedCount = baseSelectedCount + extras.length;
  const required = [2,...extras];
  const familyIndex = makePrimeFamilyIndex(primes.slice(0,basePrimeCount),baseSelectedCount,[2]);
  const end = Math.min(stop,familyIndex.total);
  const requested = explicitIndices === undefined
    ? Array.from({length: Math.max(0, end-start)}, (_, offset) => start+offset)
    : [...explicitIndices];
  if (new Set(requested).size !== requested.length ||
      requested.some(index => !Number.isSafeInteger(index) || index < start || index >= end)) {
    throw new Error("invalid explicit prefix-family indices");
  }
  const excluded = primes.slice(basePrimeCount,position+1).filter(prime => !extras.includes(prime));
  const needed = Math.max(0,level-fixedCount);
  const completionPrimes = primes.slice(position+1,position+1+needed);
  if (completionPrimes.length !== needed) throw new Error("insufficient completion primes");
  const completion = completionPrimes.reduce((product,prime) => product * BigInt(prime),1n);
  const prescribedProduct = extras.reduce((product,prime) => product * BigInt(prime),1n);
  const cap = bound > 1n ? (bound-1n)*bound : 0n;
  const selected = [], pruned = [];
  for (const index of requested) {
    const product = familyIndex.at(index).reduce((value,prime) => value * BigInt(prime),prescribedProduct);
    if (product * completion <= cap) selected.push(index);
    else pruned.push(index);
  }
  const result = findHigher(level,position+1,fixedCount,String(bound),0,Infinity,required,selected,excluded);
  const verified = result.best ? verifyWitness(result.best,level) : null;
  return {...result,base_prime_count:basePrimeCount,base_selected_count:baseSelectedCount,
    prescribed_extra_primes:extras,
    ...(closedThroughPrime === undefined ? {} : {closed_through_prime:closedThroughPrime}),
    catalog_start:start,catalog_stop:end,catalog_total:familyIndex.total,
    catalog_slice_complete:explicitIndices === undefined,requested_families:requested.length,
    explicit_family_indices:explicitIndices === undefined ? null : requested,
    necessary_completion_product:String(completion),exclusive_pronic_cap:String(cap),
    product_pruned_indices:pruned,verified_witness:verified,
    before:String(bound),after:result.best?.m ?? String(bound),native_lean_verdict:null};
}

function searchAtNextPrime(prime, upper, start = 0, stop = Infinity) {
  return {...searchPrefixExtension(31,25,21,[prime],upper,start,stop),least_prime_above_97:prime};
}

if (require.main === module) {
  const [prime,upper,start="0",stop] = process.argv.slice(2);
  console.log(JSON.stringify(searchAtNextPrime(Number(prime),upper,Number(start),stop===undefined?Infinity:Number(stop)),null,2));
}
module.exports = {searchAtNextPrime,searchPrefixExtension};
