// Independent replay using geometric block concatenation in Z/pZ.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const cert = JSON.parse(readFileSync(new URL('power-output.json', import.meta.url)));

function square(x, p) {
  if (x === 0n) return true;
  let e = (p - 1n) / 2n, a = x, y = 1n;
  while (e) {
    if (e % 2n) y = y * a % p;
    a = a * a % p;
    e /= 2n;
  }
  return y === 1n;
}

// Return (10^e, (10^e-1)/9) modulo p. The affine composition also works at p=3.
function block(e, p) {
  let m = 10n % p, c = 1n, power = 1n, unit = 0n;
  while (e) {
    if (e % 2n) {
      unit = (unit * m + c) % p;
      power = power * m % p;
    }
    c = (c * m + c) % p;
    m = m * m % p;
    e /= 2n;
  }
  return [power, unit];
}

function possible(b, exp, p) {
  const [q, ones] = block(exp, p), c = (b + 5n) % 10n;
  const x = ((11n * b * q + c * ones) * q + b * ones) % p;
  return square((8n * x + 1n) % p, p);
}

function prime(n) {
  assert(Number.isSafeInteger(n) && n >= 3 && n % 2);
  for (let i = 3; i * i <= n; i += 2) assert.notEqual(n % i, 0);
  return BigInt(n);
}

let M = BigInt(cert.base_period);
assert.equal(M, 6n);
const initial = cert.base_primes.map(prime);
for (const p of initial) assert.deepEqual(block(1n+M,p),block(1n,p));
for (let b=1n; b<=9n; ++b) for (let e=1n; e<=M; ++e)
  assert.equal(initial.every(p => possible(b,e,p)), (b===5n || b===6n) && e===6n);
for (const step of cert.lifts) {
  const f = BigInt(step.factor), primes = step.primes.map(prime);
  assert(f >= 2n);
  for (const p of primes) assert.deepEqual(block(M*f,p), [1n, 0n]);
  for (const b of [5n,6n]) for (let t=0n; t<f; ++t)
    assert.equal(primes.every(p => possible(b, M*t, p)), t===0n);
  M *= f;
}
assert.equal(M, BigInt(cert.final_multiple));
assert(M > 10n**20n);
console.log('Independent modular verification passed. Final divisor', M.toString());
