"use strict";
const data = require("./diagonals.json");
function modPow(a, n, m) {
  let r = 1n;
  while (n > 0n) {
    if (n % 2n === 1n) r = r * a % m;
    a = a * a % m;
    n /= 2n;
  }
  return r;
}
function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}
function assert(ok, msg) {
  if (!ok) throw new Error(msg);
}
function prime(p) {
  for (let d = 2; d * d <= p; d++) if (p % d === 0) return false;
  return p >= 2;
}
function checkCover(part, previous, rows, choose) {
  const M = BigInt(part.modulus), m = BigInt(part.m), x = BigInt(part.x);
  const oldM = BigInt(previous.modulus);
  assert(m % oldM === BigInt(previous.m) && x % oldM === BigInt(previous.x), "earlier CRT");
  assert(modPow(x, 7n, M) === m, "seventh-power seed");
  assert(gcd(x, 6n) === 1n, "coprimality");
  let product = oldM;
  for (const [, , p] of rows) {
    assert(prime(p) && gcd(product, BigInt(p)) === 1n, "distinct prime");
    product *= BigInt(p);
  }
  assert(product === M, "exact modulus");
  for (let r = 0; r < part.period; r++) {
    const p = BigInt(choose(r));
    assert(M % p === 0n && m > p && x ** 7n > p, "proper divisor");
    assert(modPow(6n, BigInt(part.period), p) === 1n, "period");
    assert((BigInt(part.coefficient) * m * modPow(6n, BigInt(r), p) + 1n) % p === 0n, "residue");
  }
  return part.period;
}
function run() {
  const { original, third, fourth } = data;
  const a = checkCover(third, original, third.rows, t => {
    const match = third.rows.filter(([r, n]) => t % n === r);
    assert(match.length === 1, "partition modulo 36");
    return match[0][2];
  });
  const b = checkCover(fourth, third, fourth.oddHalfRows, t => {
    if (t % 2 === 0) return fourth.evenPrime;
    const u = (t - 1) / 2, match = fourth.oddHalfRows.filter(([r, n]) => u % n === r);
    assert(match.length === 1, "partition of odd classes modulo 60");
    return match[0][2];
  });
  return { checkedDiagonalResidues: [a, b], finalModulus: fourth.modulus, finalSeventhPowerSeed: fourth.x };
}
console.log(JSON.stringify(run(), null, 2));
