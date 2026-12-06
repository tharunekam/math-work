"use strict";

// Reconstruct the first genuinely nonlinear block of the ordinary moment.
// No external packages are required. Run with Node.js.

function invariant(condition, message) {
  if (!condition) throw new Error(message);
}

function positiveResidue(value, modulus) {
  return ((value % modulus) + modulus) % modulus;
}

function power(exponent) {
  return 1n << BigInt(exponent);
}

function factorial(n) {
  let product = 1n;
  for (let value = 2; value <= n; value += 1) product *= BigInt(value);
  return product;
}

function rowsFor(exponents, capacity) {
  let rows = Array(capacity).fill(1n);
  for (const exponent of exponents) {
    const weight = power(exponent);
    const old = rows;
    rows = old.slice(0, -1).map(
      (value, d) => value + BigInt(d)*weight*old[d+1]
    );
  }
  return rows;
}

function maskBits(mask, length) {
  const bits = [];
  for (let k = 0; k < length; k += 1) {
    if ((mask >> BigInt(k)) & 1n) bits.push(k);
  }
  return bits;
}

function decode(target, limit, capacity) {
  let rows = Array(capacity).fill(1n);
  const marks = [];
  for (let exponent = 1; exponent < limit; exponent += 1) {
    const weight = power(exponent);
    const difference = target - rows[1];
    invariant(difference % weight === 0n, "decoder residue");
    if ((difference / weight) & 1n) {
      marks.push(exponent);
      const old = rows;
      rows = old.slice(0, -1).map(
        (value, d) => value + BigInt(d)*weight*old[d+1]
      );
    }
  }
  invariant((target-rows[1]) % power(limit) === 0n, "final decoder residue");
  return marks;
}

function verifyNonlinearWord() {
  const results = [];
  let exactWords = 0;
  for (let R = 13; R <= 96; R += 1) {
    const M = power(R);
    const K = 3*R+4;
    const modulus = 2n*M;
    const A = 1n+9n*M+24n*M*M;
    const B = 3n+36n*M+120n*M*M;
    const D = 8n*M**3n-1908n*M*M+138n*M-9n;
    const base = [R,R+3,2*R+3];
    const priorBits = maskBits(D,K);
    const prior = base.concat(priorBits.map(offset => K+offset));
    const lowRows = rowsFor(base,8);
    const priorRows = rowsFor(prior,prior.length+6);
    const volume = power(2*K);
    invariant((priorRows[1]-A) % volume === 0n, "first full word");
    const quotient = (priorRows[1]-A)/volume;
    const H = -1837n-4761n*M-38236n*M*M-182952n*M**3n+768n*M**4n;
    const squareSum = priorBits.reduce((total, offset) => total+power(2*offset),0n);
    const twicePairs = D*D-squareSum;
    invariant(twicePairs % 2n === 0n, "elementary second sum integral");
    invariant(positiveResidue(quotient-H-lowRows[3]*twicePairs,modulus) === 0n,
      "quadratic elementary term is the only surviving nonlinear contribution");
    invariant(positiveResidue(3n*squareSum+193n,modulus) === 0n,
      "base-four geometric series with one removed bit");
    invariant(positiveResidue(3n*twicePairs-436n,modulus) === 0n,
      "squared sum minus square sum");
    invariant(positiveResidue(lowRows[3]-1n-M,modulus) === 0n,
      "third row");
    invariant(positiveResidue(priorRows[2]-1n,modulus) === 0n,
      "updated second row");
    invariant(positiveResidue(3n*quotient-(M-5075n),modulus) === 0n,
      "normalized nonlinear residue");

    const numerator = (R % 2 === 0 ? M : 5n*M) + 5075n;
    invariant(numerator % 3n === 0n, "parity-dependent ternary quotient");
    const mask = numerator/3n;
    invariant(0n <= mask && mask < modulus, "unique mask range");
    invariant(positiveResidue(quotient+mask*priorRows[2],modulus) === 0n,
      "mask solves the congruence");
    const bits = maskBits(mask,R+1);
    const ell = Math.floor(R/2);
    const count = R % 2 === 0 ? ell+2 : ell+4;
    const offsetSum = R % 2 === 0 ? ell*(ell-1)+20 : ell*ell+3*ell+21;
    invariant(bits.length === count, "parity-dependent count");
    invariant(bits.reduce((sum, value) => sum+value,0) === offsetSum,
      "parity-dependent exponent sum");
    const forced = prior.concat(bits.map(offset => 2*K+offset));
    const lowerCount = forced.length;
    const lowerSum = forced.reduce((sum, value) => sum+value,0);
    invariant(lowerCount === 2*R+count, "prior plus nonlinear count");
    invariant(lowerSum === 9*R*R-2*R-39 + 2*K*count + offsetSum,
      "prior plus nonlinear sum");
    const extra = lowerCount % 2 === 0;
    const oddCount = lowerCount + (extra ? 1 : 0);
    const oddSum = lowerSum + (extra ? 2*K+R+1 : 0);
    const leading = factorial(oddCount)*power(oddSum);
    const floorLog = factorial(oddCount).toString(2).length-1;
    const threshold = oddSum+floorLog-2*R-6;
    const actualTarget = A+B*power(threshold-1);
    invariant(actualTarget < leading, "all smaller high exponents excluded");
    for (const extraExponent of [0,11]) {
      const h=2*K+R+1+extraExponent;
      const direct=decode(A+B*power(h),2*K+R+1,forced.length+8);
      invariant(JSON.stringify(direct) === JSON.stringify(forced),
        "independent full decoder R="+R+" offset="+extraExponent);
      exactWords += 1;
    }
    if (R <= 18) results.push({R, newMarks:count, offsetSum, lowerCount, lowerSum,
      oddCount, oddSum, minimumHighExponent:threshold});
  }
  return {
    result:"passed",
    arithmetic:"BigInt",
    RRange:[13,96],
    completeDecoderWords:exactWords,
    mathematicalScope:"First nonlinear R+1-bit block starting at 2K, K=3R+4, with unrestricted remaining ordinary support. Universal proof is in NonlinearWord.md.",
    examples:results
  };
}

if (typeof module !== "undefined") module.exports={verifyNonlinearWord};
if (typeof require !== "undefined" && require.main === module) {
  console.log(JSON.stringify(verifyNonlinearWord(),null,2));
}
