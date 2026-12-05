// Check the finite arithmetic in the forced supplier of the second vertex.
import assert from "node:assert/strict";

function powMod(a, n, d) {
  let value = 1n;
  while (n > 0n) {
    if (n % 2n) value = value * a % d;
    a = a * a % d;
    n /= 2n;
  }
  return value;
}

function verify() {
  let excludedRoots = 0, factorTests = 0;
  for (let s = 5n; s <= 100001n; s += 2n) {
    if (s % 3n === 0n) continue;
    assert.notEqual(powMod(4n, s, s), 1n);
    ++excludedRoots;
  }
  for (let s = 3n; s <= 301n; s += 2n) {
    const F = s + 1n;
    const h = 4n ** F - 3n;
    for (let m = 1n; m <= 300n; ++m) {
      const D = (m + 1n) & -(m + 1n);
      if (F % D) continue;
      const divisor = 2n ** D + 1n;
      const candidate = 2n ** m * h - 1n;
      assert(divisor > 1n && divisor < candidate);
      assert.equal(candidate % divisor, 0n);
      ++factorTests;
    }
  }
  return {excludedRoots, factorTests};
}
console.log(JSON.stringify(verify()));
