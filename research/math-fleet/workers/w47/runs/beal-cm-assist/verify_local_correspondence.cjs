#!/usr/bin/env node
"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

const sourceDirectory = process.argv[2] || path.resolve(__dirname, "../../../w9061636/lean");
const names = {
  core: "FiveRealCorrespondencePolynomials",
  scaled: "FiveRealCorrespondenceScaled",
  derivative: "FiveRealCorrespondenceDerivative"
};
const expected = {
  "core": "16bf6196d9d935942d472258d1641e772f607ac5dbb8189b81dbbbcf0096b568",
  "scaled": "1f0a67f42a69d908f6b336f9c28617cc4c940fc0d974075cabb1dcc69c5f055b",
  "derivative": "fe8cacd06d1304ae37791b608fb332233e74024fd819e2fde34d640d63d0263b"
};
const sources = {};
for (const [key, name] of Object.entries(names)) {
  const bytes = fs.readFileSync(path.join(sourceDirectory, name + ".lean"));
  const digest = crypto.createHash("sha256").update(bytes).digest("hex");
  if (digest !== expected[key]) throw new Error(name + " source hash mismatch");
  sources[key] = bytes.toString("utf8");
}

function createPolynomialAlgebra(variableNames) {

  function monomial(coefficient, exponents) {
    if (coefficient === 0n) return new Map();
    return new Map([[exponents.join(","), coefficient]]);
  }

  function constant(value) {
    return monomial(BigInt(value), variableNames.map(() => 0));
  }

  function variable(index) {
    const exponents = variableNames.map((_, position) => position === index ? 1 : 0);
    return monomial(1n, exponents);
  }

  function add(left, right) {
    const result = new Map(left);
    for (const [key, coefficient] of right) {
      const next = (result.get(key) || 0n) + coefficient;
      if (next === 0n) result.delete(key);
      else result.set(key, next);
    }
    return result;
  }

  function scale(polynomial, coefficient) {
    const result = new Map();
    for (const [key, value] of polynomial) {
      const next = value * BigInt(coefficient);
      if (next !== 0n) result.set(key, next);
    }
    return result;
  }

  function subtract(left, right) {
    return add(left, scale(right, -1));
  }

  function multiply(left, right) {
    let result = new Map();
    for (const [leftKey, leftCoefficient] of left) {
      const leftExponents = leftKey.split(",").map(Number);
      for (const [rightKey, rightCoefficient] of right) {
        const rightExponents = rightKey.split(",").map(Number);
        const exponents = leftExponents.map((value, index) =>
          value + rightExponents[index]);
        result = add(result, monomial(leftCoefficient * rightCoefficient, exponents));
      }
    }
    return result;
  }

  function power(polynomial, exponent) {
    let result = constant(1);
    for (let index = 0; index < exponent; index++) {
      result = multiply(result, polynomial);
    }
    return result;
  }

  return { constant, variable, add, sub: subtract, mul: multiply, scale, pow: power };
}


function parsePolynomial(text, algebra, environment, functions = {}) {
  const tokens = text.match(/[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[()+*^\-]/g) || [];
  if (tokens.join("") !== text.replace(/\s+/g, "")) {
    throw new Error("Unrecognized expression syntax");
  }
  let position = 0;

  function atom() {
    const token = tokens[position++];
    if (token === "(") {
      const result = expression(0);
      if (tokens[position++] !== ")") throw new Error("Expected closing parenthesis");
      return result;
    }
    if (token === "-") return algebra.scale(atom(), -1);
    if (/^[0-9]+$/.test(token || "")) return algebra.constant(BigInt(token));
    if (Object.hasOwn(environment, token)) return environment[token];
    if (Object.hasOwn(functions, token)) {
      const { arity, evaluate } = functions[token];
      const arguments_ = [];
      for (let index = 0; index < arity; index++) arguments_.push(atom());
      return evaluate(...arguments_);
    }
    throw new Error("Unknown polynomial token " + token);
  }

  function expression(minimum) {
    let left = atom();
    while (position < tokens.length) {
      const token = tokens[position];
      const precedence = { "+": 10, "-": 10, "*": 20, "^": 30 }[token] ?? -1;
      if (precedence < minimum) break;
      position++;
      if (token === "^") {
        const exponent = tokens[position++];
        if (!/^[0-9]+$/.test(exponent || "")) {
          throw new Error("Nonconstant polynomial power");
        }
        left = algebra.pow(left, Number(exponent));
        continue;
      }
      const right = expression(precedence + 1);
      if (token === "+") left = algebra.add(left, right);
      else if (token === "-") left = algebra.sub(left, right);
      else left = algebra.mul(left, right);
    }
    return left;
  }

  const result = expression(0);
  if (position !== tokens.length) throw new Error("Trailing polynomial tokens");
  return result;
}


function verify(sources) {
  const variableNames = [
    "A", "B", "rho", "s", "V", "d", "fiveFactor", "derivativeFactor", "u",
    "beta", "x", "zeta"
  ];
  const algebra = createPolynomialAlgebra(variableNames);
  const environment = Object.fromEntries(
    variableNames.map((name, index) => [name, algebra.variable(index)]));
  const { add, sub, mul, scale, pow, constant } = algebra;
  const { A, B, rho, s, V, d, fiveFactor, derivativeFactor, u, beta, x, zeta } = environment;
  const expression = text => parsePolynomial(text, algebra, environment);
  
  function definition(source, name, values) {
    const declaration = source.indexOf("def " + name + " ");
    if (declaration < 0) throw new Error("Missing definition " + name);
    const start = source.indexOf(":=", declaration) + 2;
    const end = source.indexOf("\n\n", start);
    return parsePolynomial(source.slice(start, end), algebra, values);
  }
  
  const coreValues = {
    A, B, r: mul(pow(u, 4), rho), s,
    v: mul(pow(u, 5), V), z: add(s, mul(pow(u, 2), d))
  };
  const relation = definition(sources.core, "correspondence", coreValues);
  const denominator = definition(sources.core, "ordinateDenominator", coreValues);
  const numerator = definition(sources.core, "ordinateNumerator", coreValues);
  const scaledRelation = definition(sources.scaled, "scaledCorrespondence", environment);
  const scaledDenominator = definition(sources.scaled, "scaledDenominator", environment);
  const scaledError = definition(sources.scaled, "scaledOrdinateError", environment);
  const fiveRelation = expression("5 - u^8 * fiveFactor");
  const derivativeRelation = expression("3*s^5 + 15*A*s^2 + 6*B - u^8*derivativeFactor");
  
  const residuals = {};
  residuals.correspondence = sub(
    sub(relation, mul(pow(u, 4), scaledRelation)),
    mul(expression("u^2*d*(s^3+A)+2*A*s"), fiveRelation));
  residuals.denominator = sub(denominator, mul(pow(u, 2), scaledDenominator));
  residuals.ordinate = sub(
    sub(
      sub(add(numerator, scale(mul(denominator, mul(pow(u, 5), V)), 2)),
        mul(pow(u, 8), scaledError)),
      mul(expression("u^5*V*((1-u^4*rho)*s^3-u^2*(1+u^4*rho)*s^2*d-(1+u^4*rho)*A)"),
        fiveRelation)),
    mul(expression("2*s+(1+u^4*rho)*u^2*d"), derivativeRelation));
  
  const derivativeFactorValue = definition(
    sources.derivative, "freyDerivativeFactor", environment);
  residuals.derivative = sub(
    sub(
      sub(expression("3*(beta+u^2*beta*x)^5+15*A*(beta+u^2*beta*x)^2+6*B"),
        mul(pow(u, 8), derivativeFactorValue)),
      expression("3*(beta^5+12*B)")),
    mul(expression("-6*B+3*beta^5*u^2*x+6*beta^5*u^4*x^2+6*beta^5*u^6*x^3+3*beta^5*u^8*x^4+3*A*(beta+u^2*beta*x)^2"),
      fiveRelation));
  const cyclotomic = expression("zeta^4+zeta^3+zeta^2+zeta+1");
  residuals.real_root = sub(
    expression("1+2*(zeta+zeta^4)-(zeta-1)^2*zeta*(zeta+1)"), cyclotomic);
  residuals.five_uniformizer = sub(
    expression("5*zeta*(zeta^2-zeta+1)+(zeta-1)^4"), cyclotomic);
  
  const reducedValues = { ...environment, A: constant(0), rho: constant(2), u: constant(0) };
  const reducedRelation = definition(sources.scaled, "scaledCorrespondence", reducedValues);
  residuals.characteristic_five_relation = sub(
    sub(reducedRelation, expression("4*s^2*(d-2*s)*(d+2*s)")),
    expression("20*s^4"));
  residuals.reduced_denominator = sub(
    definition(sources.scaled, "scaledDenominator", reducedValues), expression("s^2*d"));
  
  const results = {};
  for (const [name, residual] of Object.entries(residuals)) {
    results[name] = { residual_terms: residual.size };
    if (residual.size !== 0) throw new Error(name + " certificate failed");
  }
  return results;
}

console.log(JSON.stringify({ source_sha256: expected, source_definitions_parsed: true,
  coefficient_ring: "Z[A,B,rho,s,V,d,fiveFactor,derivativeFactor,u,beta,x,zeta]",
  certificates: verify(sources) }, null, 2));
