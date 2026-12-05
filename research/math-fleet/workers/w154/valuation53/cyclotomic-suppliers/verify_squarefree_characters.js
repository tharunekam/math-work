"use strict";

function check(condition, context) {
  if (!condition) throw new Error("failed check at " + context);
}

function modPower(base, exponent, modulus) {
  let value = 1;
  while (exponent > 0) {
    if (exponent % 2 === 1) value = value * base % modulus;
    base = base * base % modulus;
    exponent = Math.floor(exponent / 2);
  }
  return value;
}

function chi3(s) {
  return [0, 1, -1][s % 3];
}

function chi5(s) {
  return [0, 1, -1, -1, 1][s % 5];
}

function accepted(s, parity) {
  const epsilon = parity === 0 ? 1 : -1;
  return (s % 3 === 0 || chi3(s) === epsilon)
    && (s % 5 === 0 || chi5(s) === -epsilon);
}

function factor(n) {
  const result = [];
  for (let p = 2; p * p <= n; p++) {
    if (n % p !== 0) continue;
    let exponent = 0;
    while (n % p === 0) {
      n /= p;
      exponent++;
    }
    result.push([p, exponent]);
  }
  if (n !== 1) result.push([n, 1]);
  return result;
}

function characterSum(factors, character) {
  let product = 1;
  for (const [p, exponent] of factors) {
    let local = 1;
    let term = 1;
    for (let j = 1; j <= exponent; j++) {
      term *= character(p);
      local += term;
    }
    check(local >= 0, [p, exponent, "local"]);
    product *= local;
  }
  return product;
}

function main() {
  let congruences = 0;
  for (let t = 1; t <= 32; t++) {
    for (let s = 1; s <= 255; s += 2) {
      const L = 2 ** t * s;
      if (L < 6) continue;
      const forcedComposite = (L + 1) % 3 === 0 || (L + 1) % 5 === 0
        || (4 * modPower(2, L, 11) - 3) % 11 === 0;
      check(forcedComposite !== accepted(s, t % 2), [t, s, "congruence"]);
      congruences++;
    }
  }

  const classKernel = [];
  for (let s = 0; s < 15; s++) {
    if (chi3(s) * chi5(s) === 1) classKernel.push(s);
  }
  check(String(classKernel) === "1,2,4,8", "character kernel");

  const limit = 20000;
  const divisors = Array.from({length: limit + 1}, () => []);
  for (let s = 1; s <= limit; s++) {
    for (let D = s; D <= limit; D += s) divisors[D].push(s);
  }

  let allDivisorCounts = 0, unitDivisorCounts = 0;
  for (let D = 1; D <= limit; D += 2) {
    const all = divisors[D];
    const unit = all.filter(s => s % 3 !== 0 && s % 5 !== 0);
    let D0 = D;
    while (D0 % 3 === 0) D0 /= 3;
    while (D0 % 5 === 0) D0 /= 5;
    const factors = factor(D0);
    const h3 = characterSum(factors, chi3);
    const h5 = characterSum(factors, chi5);
    const h15 = characterSum(factors, s => chi3(s) * chi5(s));
    const numMinus = unit.filter(s => chi3(s) * chi5(s) === -1).length;
    check(2 * numMinus === unit.length - h15, [D, "product count"]);
    for (let parity = 0; parity <= 1; parity++) {
      const epsilon = parity === 0 ? 1 : -1;
      const nAll = all.filter(s => s > 1 && accepted(s, parity)).length;
      const nUnit = unit.filter(s => s > 1 && accepted(s, parity)).length;
      check(4 * nUnit === unit.length + epsilon * (h3 - h5) - h15,
        [D, parity, "fixed parity"]);
      check(nAll <= all.length - unit.length + numMinus, [D, parity, "general bound"]);
      if (D === D0) {
        check(nAll <= Math.floor(all.length / 2), [D, parity, "half bound"]);
        unitDivisorCounts++;
      }
      allDivisorCounts++;
    }
  }
  return {congruences, classKernel, allDivisorCounts, unitDivisorCounts};
}

console.log(JSON.stringify(main()));
