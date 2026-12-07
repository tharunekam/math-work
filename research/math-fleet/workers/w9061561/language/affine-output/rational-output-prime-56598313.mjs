// node rational-output-prime-56598313.mjs
const p = 56598313;
const P = BigInt(p);
const modulus = P * P;
function check(ok, message) { if (!ok) throw new Error(message); }
function power(base, exponent, mod) {
  let result = 1n;
  while (exponent) {
    if (exponent & 1n) result = result * base % mod;
    base = base * base % mod;
    exponent >>= 1n;
  }
  return result;
}
for (let d = 2; d * d <= p; d++) check(p % d !== 0, "primality");
const divisors = [2, 3, 31, 127, 599];
check(8 * 3 * 31 * 127 * 599 === p - 1, "complete factorization");
for (const d of divisors)
  check(power(10n, (P - 1n) / BigInt(d), P) !== 1n, "primitive root modulo p");
check(power(10n, P - 1n, modulus) === 1n, "Wieferich identity");
check(power(10n, P - 1n, modulus * P) !== 1n, "exact valuation two");

// Determine every possible difference word, preserving the six-digit width.
let masks = Uint16Array.of(1023);
for (let width = 0; width < 6; width++) {
  const next = new Uint16Array(10 * masks.length);
  for (let i = 0; i < masks.length; i++) for (let d = 0; d <= 9; d++)
    next[10 * i + d] = ((masks[i] << d) | (masks[i] >> d)) & 1023;
  masks = next;
}
let physical = 0;
for (const mask of masks) if (mask) physical++;
check(physical === 741255, "six-digit language");

const count = 59;
const upper = new Array(count);
const tiny = new Array(count);
for (let i = 0; i < count; i++) {
  const k = BigInt(i + 1);
  const lift = power(k, P, modulus);
  check(lift % P === k && power(lift, P-1n, modulus) === 1n, "subgroup membership");
  upper[i] = Number(lift / P);
  tiny[i] = Math.floor(1000000 * Number(k) / p);
}

const firstRejection = new Array(count).fill(0);
let survivors = 0;
for (let label = 0; label < p; label++) {
  let rejected = false;
  for (let i = 0; i < count; i++) {
    const y = (upper[i] + label * (i + 1)) % p;
    const firstSix = Math.floor((1000000 * y + tiny[i]) / p);
    if (!masks[firstSix]) {
      firstRejection[i]++;
      rejected = true;
      break;
    }
  }
  if (!rejected) survivors++;
}
check(!survivors, "an orbit survived");
console.log(JSON.stringify({p, order:p-1, factors:[2,2,2,3,31,127,599], physical,
  numberOfCosets:p, lifts:count, firstRejection, survivors}, null, 2));
