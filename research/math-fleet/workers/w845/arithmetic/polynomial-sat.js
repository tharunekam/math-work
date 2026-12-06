"use strict";

const {makeCircuit} = require("./global-coefficient-sat");
const {expandFrozenProduct} = require("./multilinear-product");
const {makeWeightedIntervals} = require("./weighted-intervals");

function buildPolynomialProblem(Solver, options) {
  const expansion = expandFrozenProduct(options);
  const solver = new Solver();
  const circuit = makeCircuit(solver);
  const variables = expansion.variables.map(() => circuit.variable());
  const intervals = makeWeightedIntervals(circuit.variable, circuit.clause);
  const monomials = new Map();
  function signLiteral(monomial) {
    if (monomials.has(monomial)) return monomials.get(monomial);
    let sign = circuit.truth;
    for (const index of monomial.split(",")) sign = -circuit.xor(sign, variables[Number(index)]);
    monomials.set(monomial, sign);
    return sign;
  }

  let maximumCoefficientBound = 0n;
  let maximumMonomialOrder = 0;
  for (const polynomial of expansion.coefficients) {
    let baseline = polynomial.get("") || 0n;
    let coefficientBound = baseline < 0n ? -baseline : baseline;
    const terms = [];
    for (const [monomial, coefficient] of polynomial) {
      if (monomial === "") continue;
      if (coefficient > BigInt(Number.MAX_SAFE_INTEGER) || coefficient < BigInt(Number.MIN_SAFE_INTEGER)) {
        throw Error("weighted interval requires more integer precision");
      }
      baseline += coefficient;
      coefficientBound += coefficient < 0n ? -coefficient : coefficient;
      maximumMonomialOrder = Math.max(maximumMonomialOrder, monomial.split(",").length);
      terms.push({literal: -signLiteral(monomial), weight: Number(coefficient)});
    }
    if (coefficientBound > maximumCoefficientBound) maximumCoefficientBound = coefficientBound;
    const parity = (baseline % 2n + 2n) % 2n;
    const lower = Number((baseline - parity) / 2n);
    const upper = Number((baseline + parity) / 2n);
    intervals.requireInterval(terms, lower, upper);
  }

  function readModel() {
    const model = solver.get_model();
    const signs = variables.map(literal => model[literal - 1] === 1 ? 1 : -1);
    const result = expansion.checkModel(signs);
    if (!result.flat) throw Error("SAT model failed exact flatness replay");
    return result;
  }

  return {
    solver, circuit, variables, expansion, readModel,
    metadata: {
      horizon: options.horizon,
      fixedThrough: options.fixedThrough,
      sign_variables: variables.length,
      ...circuit.counts,
      interval_gates: intervals.statistics().gates,
      maximum_monomial_order: maximumMonomialOrder,
      maximum_coefficient_bound: String(maximumCoefficientBound)
    }
  };
}

module.exports = {buildPolynomialProblem};
