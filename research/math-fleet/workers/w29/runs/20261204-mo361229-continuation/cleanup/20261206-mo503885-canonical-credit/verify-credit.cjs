'use strict';

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const receipt = require('./receipt.json');
const credit = receipt.official_credit;
const signed = credit.credential;
const key = credit.independently_published_key;

function canonical(value) {
  if (Array.isArray(value)) return value.map(canonical);
  if (value === null || typeof value !== 'object') return value;
  return Object.fromEntries(Object.keys(value).sort().map(name => [name, canonical(value[name])]));
}

assert.equal(key.keyId, signed.certificate.keyId);
assert.equal(key.publicKey, signed.publicKey);
assert.equal(key.algorithm, 'Ed25519');
assert.equal(signed.algorithm, key.algorithm);
const payload = Buffer.from(JSON.stringify(canonical(signed.certificate)), 'utf8');
const signature = Buffer.from(signed.signature, 'base64url');
const publicKey = crypto.createPublicKey(key.publicKeyPem);
assert(crypto.verify(null, payload, publicKey, signature));
assert(!crypto.verify(null, Buffer.concat([payload, Buffer.from(' ')]), publicKey, signature));
assert.equal(crypto.createHash('sha512').update(payload).digest('hex'), credit.independent_verification.sha512);
assert.equal(signed.certificate.problem.id, 'mo-503885');
assert.equal(signed.certificate.holder.handle, 'tharunekam');
assert.equal(signed.certificate.holder.sharePercent, 100);
assert.equal(signed.certificate.firstSolution, false);
console.log('Verified contribution certificate ' + signed.id + ' for ' + signed.certificate.problem.id);
