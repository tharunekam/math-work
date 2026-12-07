import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {certifyEllipticPrime} from './AtkinMorain.mjs';
import {certifyHints,periodDivisor} from './powers-arithmetic.mjs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const record=read('L5103-P603.json');
const target=read('seven-progression-products-22.json').find(r=>r.T===10206);
assert.equal(target.cofactor,record.n);
assert.equal(record.n.length,603);
assert(certifyEllipticPrime(record.n,record.cert,certifyHints(record.prime_proofs)));
const p=BigInt(record.n);
assert.equal(periodDivisor(10206)%p,0n);
for(const d of [2,3,7])assert.notEqual(periodDivisor(10206/d)%p,0n);
console.log('Certified 603-digit characteristic of exact pair period 10206,',record.cert.length,'elliptic nodes.');
