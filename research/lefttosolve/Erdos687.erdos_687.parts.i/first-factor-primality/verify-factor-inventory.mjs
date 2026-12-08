import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const path = '../rank-maximizer-census/';
const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url)));
const witnesses = read(path + 'first-witnesses.json').examples;
const multiplicities = read(path + 'first-multiplicities.json');
const required = new Set(read('certificates.json').required.map(String));
const physical = new Set();
for (const {smallPrimes, extraPrimeByOffset} of Object.values(witnesses)) {
  for (const prime of smallPrimes) physical.add(String(prime));
  for (const [, prime] of extraPrimeByOffset) physical.add(String(prime));
}
for (const rank of Object.values(multiplicities.factorizations)) {
  for (const factors of Object.values(rank)) for (const prime of factors) physical.add(String(prime));
}
assert.deepEqual(physical, required);
assert.equal(required.size, 93);
assert.equal(Object.values(multiplicities.counts).reduce((a, b) => a + b, 0), 98);
console.log('All 93 prime labels in the 98 first-start moduli occur in the Lean theorem.');
