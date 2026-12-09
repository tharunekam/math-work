"use strict";

function constant(value) {
  return new Map([["", BigInt(value)]]);
}

function variable(name) {
  return new Map([[name, 1n]]);
}

function add(...polynomials) {
  const result = new Map();
  for (const polynomial of polynomials) {
    for (const [monomial, coefficient] of polynomial) {
      const value = (result.get(monomial) || 0n) + coefficient;
      if (value === 0n) result.delete(monomial);
      else result.set(monomial, value);
    }
  }
  return result;
}

function scale(polynomial, multiplier) {
  const result = new Map();
  for (const [monomial, coefficient] of polynomial) {
    const value = coefficient * BigInt(multiplier);
    if (value !== 0n) result.set(monomial, value);
  }
  return result;
}

function multiply(...polynomials) {
  let result = constant(1);
  for (const polynomial of polynomials) {
    const product = new Map();
    for (const [left, leftCoefficient] of result) {
      for (const [right, rightCoefficient] of polynomial) {
        const factors = [];
        if (left) factors.push(...left.split("*"));
        if (right) factors.push(...right.split("*"));
        const monomial = factors.sort().join("*");
        const value = (product.get(monomial) || 0n) + leftCoefficient*rightCoefficient;
        if (value === 0n) product.delete(monomial);
        else product.set(monomial, value);
      }
    }
    result = product;
  }
  return result;
}

function square(polynomial) {
  return multiply(polynomial, polynomial);
}

function subtract(left, right) {
  return add(left, scale(right, -1));
}

function run() {
  const weight = [0, 1, 2].map(i => variable("w"+i));
  const x = [0, 1, 2].map(i => variable("x"+i));
  const y = [0, 1, 2].map(i => variable("y"+i));
  const r = [0, 1, 2].map(i => variable("r"+i));
  const z = [0, 1, 2].map(i => variable("z"+i));
  const h = variable("h");
  const t = variable("t");
  const sumWeight = add(...weight);
  const weightEquation = subtract(sumWeight, constant(1));
  const meanX = add(...weight.map((w, i) => multiply(w, r[i])));
  const meanY = add(...weight.map((w, i) => multiply(w, z[i])));
  const centerX = add(...weight.map((w, i) => multiply(w, x[i])));
  const centerY = add(...weight.map((w, i) => multiply(w, y[i])));
  const mateMoment = add(...weight.map((w, i) => multiply(w, add(square(r[i]), square(z[i])))));
  const variance = add(...weight.map((w, i) => multiply(w,
    add(square(subtract(r[i], meanX)), square(subtract(z[i], meanY))))));
  const projection = add(...weight.map((w, i) =>
    multiply(w, add(multiply(x[i], r[i]), multiply(y[i], z[i])))));
  const pairs = [[0, 1], [0, 2], [1, 2]];
  const pairWeights = add(...pairs.map(([i, j]) => multiply(weight[i], weight[j])));
  const pairVariance = add(...pairs.map(([i, j]) => multiply(weight[i], weight[j],
    add(square(subtract(r[i], r[j])), square(subtract(z[i], z[j]))))));
  const varianceCertificate = multiply(
    subtract(add(square(meanX), square(meanY)), mateMoment), weightEquation);
  const varianceResidual = subtract(subtract(variance, pairVariance), varianceCertificate);

  const squaredSum = add(...weight.map((w, i) => multiply(w, add(
    square(add(multiply(t, subtract(r[i], meanX)), multiply(h, x[i]))),
    square(add(multiply(t, subtract(z[i], meanY)), multiply(h, y[i])))
  ))));
  const claimedExpansion = add(multiply(square(t), variance),
    scale(multiply(t, h, projection), 2), multiply(square(h), square(t)));
  const lengthEquations = add(...weight.map((w, i) =>
    multiply(square(h), w, subtract(add(square(x[i]), square(y[i])), square(t)))));
  const squaredSumCertificate = add(
    scale(multiply(t, h, meanX, centerX), -2),
    scale(multiply(t, h, meanY, centerY), -2),
    lengthEquations,
    multiply(square(h), square(t), weightEquation));
  const squaredSumResidual = subtract(subtract(squaredSum, claimedExpansion), squaredSumCertificate);
  const weightResidual = subtract(
    scale(subtract(square(sumWeight), scale(pairWeights, 3)), 2),
    add(...pairs.map(([i, j]) => square(subtract(weight[i], weight[j])))));

  const identities = [
    { name: "pair_weight_bound", residual_terms: weightResidual.size },
    { name: "weighted_variance", residual_terms: varianceResidual.size,
      expanded_variance_terms: variance.size, certificate_terms: varianceCertificate.size },
    { name: "centered_weighted_squares", residual_terms: squaredSumResidual.size,
      expanded_sum_terms: squaredSum.size, certificate_terms: squaredSumCertificate.size }
  ];
  if (identities.some(identity => identity.residual_terms !== 0)) {
    throw new Error("A weighted-mate polynomial certificate failed");
  }
  return { runtime: "OpenAI code-mode V8", arithmetic: "exact integer polynomial coefficients",
    identities, passed: true };
}

module.exports = { run };
if (require.main === module) {
  process.stdout.write(JSON.stringify(run(), null, 2) + "\n");
}
