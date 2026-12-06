"use strict";

// Exact verifier for the affine adjacent-triple high-word obstruction.
// Run with Node.js. Every calculation uses BigInt or sparse integer polynomials.

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function polynomial(terms) {
  const out = new Map();
  for (const [mDegree, zDegree, coefficient] of terms) {
    const key = mDegree + "," + zDegree;
    const value = (out.get(key) || 0n) + BigInt(coefficient);
    if (value === 0n) out.delete(key);
    else out.set(key, value);
  }
  return out;
}

function add(left, right) {
  const out = new Map(left);
  for (const [key, coefficient] of right) {
    const value = (out.get(key) || 0n) + coefficient;
    if (value === 0n) out.delete(key);
    else out.set(key, value);
  }
  return out;
}

function multiply(left, right) {
  const terms = [];
  for (const [leftKey, leftCoefficient] of left) {
    const [leftM, leftZ] = leftKey.split(",").map(Number);
    for (const [rightKey, rightCoefficient] of right) {
      const [rightM, rightZ] = rightKey.split(",").map(Number);
      terms.push([leftM + rightM, leftZ + rightZ, leftCoefficient * rightCoefficient]);
    }
  }
  return polynomial(terms);
}

function scale(value, coefficient) {
  return multiply(value, polynomial([[0, 0, coefficient]]));
}

function equal(left, right) {
  return left.size === right.size &&
    [...left].every(([key, coefficient]) => right.get(key) === coefficient);
}

function moment(weights, parameter) {
  let elementary = [polynomial([[0, 0, 1]])];
  for (const weight of weights) {
    const next = elementary.concat([new Map()]);
    for (let degree = 1; degree < next.length; degree += 1) {
      next[degree] = add(next[degree], multiply(elementary[degree - 1], weight));
    }
    elementary = next;
  }
  let rising = 1n;
  let result = new Map();
  for (let degree = 0; degree < elementary.length; degree += 1) {
    if (degree > 0) rising *= BigInt(parameter + degree - 1);
    result = add(result, scale(elementary[degree], rising));
  }
  return result;
}

function momentPolynomialParameter(weights, parameter) {
  let elementary = [polynomial([[0,0,1]])];
  for (const weight of weights) {
    const next = elementary.concat([new Map()]);
    for (let degree = 1; degree < next.length; degree += 1) {
      next[degree] = add(next[degree], multiply(elementary[degree-1], weight));
    }
    elementary = next;
  }
  let rising = polynomial([[0,0,1]]);
  let result = new Map();
  for (let degree = 0; degree < elementary.length; degree += 1) {
    if (degree > 0) rising = multiply(rising,
      add(parameter, polynomial([[0,0,degree-1]])));
    result = add(result, multiply(elementary[degree], rising));
  }
  return result;
}

function factorial(n) {
  let value = 1n;
  for (let k = 2; k <= n; k += 1) value *= BigInt(k);
  return value;
}

function floorLogTwo(n) {
  assert(n > 0n, "logarithm domain");
  return n.toString(2).length - 1;
}

function twoPower(n) {
  assert(Number.isSafeInteger(n) && n >= 0, "exponent domain");
  return 1n << BigInt(n);
}

// The finite word obtained by ordinary greedy inversion modulo 2^(last+1).
// This deliberately continues after a real overshoot. Its invariant is exact
// congruence. Positivity is used separately in the mathematical proof.
function lowWord(target, last, rowCapacity) {
  let rows = Array(rowCapacity).fill(1n);
  const exponents = [];
  for (let exponent = 1; exponent <= last; exponent += 1) {
    const weight = twoPower(exponent);
    const difference = target - rows[1];
    assert(difference % weight === 0n, "incoming residue");
    assert(rows[2] % 2n === 1n, "ordinary second row must be odd");
    const take = (difference / weight) & 1n;
    if (take === 1n) {
      exponents.push(exponent);
      const old = rows;
      rows = old.slice(0, -1).map(
        (value, parameter) => value + BigInt(parameter) * weight * old[parameter + 1]
      );
    }
    assert((target - rows[1]) % (2n * weight) === 0n, "outgoing residue");
  }
  return { exponents, value: rows[1] };
}

function verifyAdjacentHighWord() {
  const M = polynomial([[1, 0, 1]]);
  const Z = polynomial([[0, 1, 1]]);
  const A = polynomial([[0, 0, 1], [1, 0, 9], [2, 0, 24]]);
  const B = polynomial([[0, 0, 3], [1, 0, 36], [2, 0, 120]]);
  const prefix = [M, scale(M, 8), polynomial([[2, 0, 8]])];
  const first = polynomial([
    [0, 0, 1], [1, 0, 9], [2, 0, 24], [3, 0, 144], [4, 0, 384]
  ]);
  const second = polynomial([
    [0, 0, 1], [1, 0, 18], [2, 0, 64], [3, 0, 432], [4, 0, 1536]
  ]);
  assert(equal(moment([M, scale(M, 2), Z], 3), add(A, multiply(B, Z))),
    "exceptional affine target");
  assert(equal(moment(prefix, 1), first), "ordinary first row");
  assert(equal(moment(prefix, 2), second), "ordinary second row");
  const d = Z;
  const d1 = add(d, polynomial([[0,0,1]]));
  const d2 = add(d, polynomial([[0,0,2]]));
  const generalRow = add(polynomial([[0,0,1]]),
    add(multiply(d, polynomial([[1,0,9],[2,0,8]])),
      add(multiply(multiply(d,d1), polynomial([[2,0,8],[3,0,72]])),
        multiply(multiply(multiply(d,d1),d2), polynomial([[4,0,64]])))));
  assert(equal(momentPolynomialParameter(prefix,d), generalRow),
    "universal prefix row in M and d");
  assert(equal(first, add(A, polynomial([[3, 0, 144], [4, 0, 384]]))),
    "offset-nine first row");
  assert(equal(second, add(polynomial([[0, 0, 1]]),
    multiply(M, polynomial([[0, 0, 18], [1, 0, 64], [2, 0, 432], [3, 0, 1536]])))),
    "second row residue modulo M");

  // The two inequalities used in the uniform target upper bound after M=16+z.
  const shiftedM = polynomial([[0, 0, 16], [1, 0, 1]]);
  const shiftedSquare = multiply(shiftedM, shiftedM);
  const upperA = add(
    scale(shiftedSquare, 8),
    scale(add(polynomial([[0, 0, 1]]), scale(shiftedM, 9)), -1)
  );
  const upperB = add(
    scale(shiftedSquare, 8),
    scale(add(polynomial([[0, 0, 4]]), scale(shiftedM, 36)), -1)
  );
  assert([...upperA.values()].every(value => value > 0n), "32M^2-A positivity");
  assert([...upperB.values()].every(value => value > 0n), "128M^2-(B+1) positivity");

  const offset = polynomial([[0, 0, 9], [1, 0, 24]]);
  const secondBlockMask = polynomial([[0, 0, -9], [1, 0, 138], [2, 0, 12]]);
  const fullBlockMask = polynomial([
    [0, 0, -9], [1, 0, 138], [2, 0, -1908], [3, 0, 8]
  ]);
  function assertCongruence(mask, baseDegree) {
    const residue = add(multiply(mask, second), offset);
    for (const [key, coefficient] of residue) {
      const [mDegree, zDegree] = key.split(",").map(Number);
      assert(zDegree === 0 && mDegree >= baseDegree, "lower congruence coefficient");
      if (mDegree === baseDegree) assert(coefficient % 16n === 0n,
        "lowest congruence coefficient divisible by16");
    }
    // For M divisible by16, every higher term is also divisible by16*M^baseDegree.
    return residue;
  }
  assertCongruence(secondBlockMask, 2);
  const fullResidue = assertCongruence(fullBlockMask, 3);
  assert([...fullResidue.values()].every(value => value % 16n === 0n),
    "full-word polynomial identity valid for every integer M");

  let exactWords = 0;
  let forcedMarks = 0;
  const lowerBounds = [];
  for (let R = 1; R <= 64; R += 1) {
    const m = twoPower(R);
    const a = 1n + 9n*m + 24n*m*m;
    const bCoefficient = 3n + 36n*m + 120n*m*m;
    const K = 3*R + 4;
    const expected = [R, R+3, 2*R+3];
    for (let offset = 0; offset < R; offset += 1) {
      if (R <= 3 || offset !== 3) expected.push(K + offset);
    }
    const sum = expected.reduce((total, value) => total + value, 0);
    const count = expected.length;
    const expectedTwiceSum = R <= 3 ? 7*R*R + 15*R + 12 : 7*R*R + 9*R - 2;
    assert(2*sum === expectedTwiceSum, "forced exponent sum");
    assert(count === (R <= 3 ? R+3 : R+2), "forced mark count");
    let mask = 0n;
    for (const exponent of expected.filter(value => value >= K)) {
      mask += twoPower(exponent-K);
    }
    assert(mask === (R <= 3 ? m-1n : m-9n), "forced high mask");

    for (const extra of [0, 1, 7, 31]) {
      const s = 5*R + 8 + extra;
      const target = a + bCoefficient*twoPower(s);
      const word = lowWord(target, K+R-1, R+8);
      assert(JSON.stringify(word.exponents) === JSON.stringify(expected),
        "complete forced prefix R=" + R + " extra=" + extra);
      assert(factorial(count)*twoPower(sum) <= word.value, "ordinary leading monomial");
      if (R >= 4) {
        assert(target < twoPower(s+2*R+7), "uniform affine upper bound");
      }
      exactWords += 1;
      forcedMarks += count;
    }
    const leading = factorial(count)*twoPower(sum);
    let exactThreshold = 0;
    while (a + bCoefficient*twoPower(exactThreshold) < leading) exactThreshold += 1;
    const uniformThreshold = R >= 4 ?
      sum + floorLogTwo(factorial(R+2)) - 2*R - 6 : null;
    const oddSupportExtraMark = count % 2 === 0;
    const oddSupportCount = count + (oddSupportExtraMark ? 1 : 0);
    const oddSupportSum = sum + (oddSupportExtraMark ? K+R : 0);
    const oddLeading = factorial(oddSupportCount)*twoPower(oddSupportSum);
    let oddSupportThreshold = 0;
    while (a + bCoefficient*twoPower(oddSupportThreshold) < oddLeading) {
      oddSupportThreshold += 1;
    }
    const oddSupportUniformThreshold = R >= 4 ?
      oddSupportSum + floorLogTwo(factorial(oddSupportCount)) - 2*R - 6 : null;
    if (R <= 8) {
      lowerBounds.push({
        R, priorMaximumExponent: 5*R+7, forcedMarks: count,
        exponentSum: sum, exactThreshold, uniformThreshold,
        oddSupportExtraMark, oddSupportCount, oddSupportSum,
        oddSupportThreshold, oddSupportUniformThreshold
      });
    }
  }
  assert(JSON.stringify(lowerBounds.slice(0, 3).map(row => row.exactThreshold)) ===
    JSON.stringify([13, 31, 57]), "small-R exact affine bounds");
  assert(lowerBounds[3].uniformThreshold === 68, "R=4 bound");
  assert(JSON.stringify(lowerBounds.slice(0, 4).map(row => row.oddSupportThreshold)) ===
    JSON.stringify([23, 31, 76, 91]), "first odd-support bounds");
  const fullWordBounds = [];
  let fullWords = 0;
  for (let R = 1; R <= 64; R += 1) {
    const m = twoPower(R);
    const K = 3*R+4;
    const modulus = twoPower(K);
    const a = 1n+9n*m+24n*m*m;
    const bCoefficient = 3n+36n*m+120n*m*m;
    const rawMask = 8n*m*m*m-1908n*m*m+138n*m-9n;
    const mask = ((rawMask % modulus)+modulus)%modulus;
    const expected = [R,R+3,2*R+3];
    for (let offset = 0; offset < K; offset += 1) {
      if ((mask >> BigInt(offset)) & 1n) expected.push(K+offset);
    }
    const sum = expected.reduce((total, exponent) => total+exponent, 0);
    const s = 2*K+17;
    const word = lowWord(a+bCoefficient*twoPower(s), 2*K-1, 2*R+16);
    assert(JSON.stringify(word.exponents) === JSON.stringify(expected),
      "full K-bit word R=" + R);
    if (R >= 11) {
      assert(expected.length === 2*R, "full word count");
      assert(sum === 9*R*R-2*R-39, "full word exponent sum");
    }
    const extra = expected.length % 2 === 0;
    const oddCount = expected.length + (extra ? 1 : 0);
    const oddSum = sum + (extra ? 2*K : 0);
    const leading = factorial(oddCount)*twoPower(oddSum);
    let exactThreshold = 0;
    while (a+bCoefficient*twoPower(exactThreshold) < leading) exactThreshold += 1;
    const uniformThreshold = R >= 4 ?
      oddSum+floorLogTwo(factorial(oddCount))-2*R-6 : null;
    if (R <= 12) fullWordBounds.push({
      R, forcedMarks: expected.length, exponentSum: sum, oddSupportCount: oddCount,
      oddSupportSum: oddSum, exactThreshold, uniformThreshold
    });
    if (R >= 11) assert(uniformThreshold ===
      9*R*R+2*R-37+floorLogTwo(factorial(2*R+1)), "uniform full-word formula");
    fullWords += 1;
  }
  assert(fullWordBounds.find(row => row.R === 11).uniformThreshold === 1148,
    "R=11 full-word bound");
  return {
    result: "passed",
    arithmetic: "BigInt and exact sparse integer polynomials",
    symbolicIdentities: 11,
    exactWords,
    forcedMarksAcrossChecks: forcedMarks,
    RRange: [1, 64],
    highExponentOffsets: [0, 1, 7, 31],
    lowerBounds,
    fullWords,
    fullWordRRange: [1,64],
    fullWordBounds,
    scope: "Finite independent replay of the stated symbolic identities and forced words. Universal quantifiers are justified in the companion proof. Lean kernel replay is pending."
  };
}

if (typeof module !== "undefined") module.exports = { verifyAdjacentHighWord };
if (typeof require !== "undefined" && require.main === module) {
  console.log(JSON.stringify(verifyAdjacentHighWord(), null, 2));
}
