"use strict";

function powerMod(base, exponent, modulus) {
  let value = 1n;
  while (exponent > 0) {
    if (exponent % 2) value = value * base % modulus;
    base = base * base % modulus;
    exponent = Math.floor(exponent / 2);
  }
  return value;
}

function check(limit, print) {
  const composite = new Uint8Array(Math.floor(limit / 2) + 1);
  for (let p = 3; p * p <= limit; p += 2) {
    if (composite[p >> 1]) continue;
    for (let j = p * p; j <= limit; j += 2 * p) composite[j >> 1] = 1;
  }
  let eligible = 0;
  print("p and 10^(p-1) mod p^3 for base-10 Wieferich primes:");
  for (let p = 3; p <= limit; p += 2) {
    if (p === 5 || composite[p >> 1]) continue;
    eligible++;
    const base = BigInt(p);
    const square = base * base;
    if (powerMod(10n, p - 1, square) !== 1n) continue;
    const cubeResidue = powerMod(10n, p - 1, square * base);
    print(p + " " + cubeResidue);
  }
  print("Eligible primes through " + limit + ": " + eligible);
}

if (typeof module !== "undefined" && require.main === module) {
  check(2 ** 26, console.log);
}
