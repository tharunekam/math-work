"use strict";
const fs = require("node:fs");

function audit(path) {
  const vector = JSON.parse(fs.readFileSync(path, "utf8"));
  const primes = [];
  for (let value = 2; value <= vector.last_prime; value++) {
    let isPrime = true;
    for (const divisor of primes) {
      if (divisor * divisor > value) break;
      if (value % divisor === 0) {
        isPrime = false;
        break;
      }
    }
    if (isPrime) primes.push(value);
  }
  if (primes.length !== vector.prime_count || primes.at(-1) !== vector.last_prime ||
      vector.residues.length !== primes.length) throw new Error("Prime inventory mismatch");
  const multiplicity = new Uint16Array(vector.gap + 1);
  for (const [index, prime] of primes.entries()) {
    const residue = vector.residues[index];
    if (!Number.isInteger(residue) || residue < 0 || residue >= prime) {
      throw new Error("Noncanonical residue for prime " + prime);
    }
    for (let site = residue; site <= vector.gap; site += prime) multiplicity[site]++;
  }
  let incidence = 0, single = 0, maximum = 0;
  const unmarked = [];
  for (const [site, count] of multiplicity.entries()) {
    incidence += count;
    single += Number(count === 1);
    maximum = Math.max(maximum, count);
    if (count === 0) unmarked.push(site);
  }
  if (unmarked.length !== 2 || unmarked[0] !== 0 || unmarked[1] !== vector.gap) {
    throw new Error("Uncovered set does not equal the two endpoints");
  }
  return {cutoff: vector.last_prime, prime_count: primes.length, gap: vector.gap,
          unmarked, incidence, single, maximum};
}

if (process.argv.length < 3) throw new Error("Pass the residue vector file names");
console.log(JSON.stringify(process.argv.slice(2).map(audit), null, 2));
