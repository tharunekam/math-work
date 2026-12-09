"use strict";

function verifyWitness(witness, minimumCount = 0) {
  const m = BigInt(witness.m);
  if (m < 1n) throw new Error("the witness must be positive");
  const support = new Set();
  const sides = [];
  for (const [name, factors, expected] of [["left", witness.left, m], ["right", witness.right, m + 1n]]) {
    let product = 1n;
    for (const [rawPrime, exponent] of factors) {
      const prime = BigInt(rawPrime);
      if (prime < 2n || !Number.isSafeInteger(exponent) || exponent < 1) {
        throw new Error("invalid prime-power entry");
      }
      for (let divisor = 2n; divisor * divisor <= prime; divisor++) {
        if (prime % divisor === 0n) throw new Error("composite displayed factor");
      }
      if (support.has(String(prime))) throw new Error("support prime occurs more than once");
      support.add(String(prime));
      product *= prime ** BigInt(exponent);
    }
    if (product !== expected) throw new Error("the factor product differs from its neighbor");
    sides.push({ side: name, product: String(product), distinct: factors.length });
  }
  if (support.size < minimumCount) throw new Error("insufficient distinct prime factors");
  return { m: String(m), factor_count: support.size, sides,
    method: "Exact BigInt products and trial division through each displayed prime's square root",
    native_lean_verdict: null };
}

module.exports = { verifyWitness };
