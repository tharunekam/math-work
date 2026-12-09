"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

const sourcePath = process.argv[2] || path.resolve(
  __dirname, "../../../w9061636/lean/FiveRealCorrespondencePolynomials.lean");
const bytes = fs.readFileSync(sourcePath);
const source = bytes.toString("utf8");
const sourceSha = crypto.createHash("sha256").update(bytes).digest("hex");
const expectedSha = "16bf6196d9d935942d472258d1641e772f607ac5dbb8189b81dbbbcf0096b568";
if (sourceSha !== expectedSha) throw new Error("Lean source SHA-256 mismatch");

function createPolynomialAlgebra() {
  const variableNames = ["A", "B", "s", "z", "v", "r"];

  function monomial(coefficient, exponents) {
    if (coefficient === 0n) return new Map();
    return new Map([[exponents.join(","), coefficient]]);
  }

  function constant(value) {
    return monomial(BigInt(value), [0, 0, 0, 0, 0, 0]);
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

const algebra = createPolynomialAlgebra();
const variableNames = ["A", "B", "s", "z", "v", "r"];
const environment = Object.fromEntries(
  variableNames.map((name, index) => [name, algebra.variable(index)]));

function definitionBody(name) {
  const index = source.indexOf("def " + name + " ");
  if (index < 0) throw new Error("Missing definition " + name);
  const start = source.indexOf(":=", index) + 2;
  const end = source.indexOf("\n\n", start);
  return source.slice(start, end);
}

const functions = {
  freyValue: {
    arity: 3,
    evaluate(A, B, x) {
      return parsePolynomial(definitionBody("freyValue"), algebra, { A, B, x });
    }
  },
  relationMultiplier: {
    arity: 6,
    evaluate(A, B, r, s, v, z) {
      return parsePolynomial(
        definitionBody("relationMultiplier"), algebra, { A, B, r, s, v, z });
    }
  }
};

const polynomial = name => parsePolynomial(
  definitionBody(name), algebra, environment, functions);
const relation = polynomial("correspondence");
const numerator = polynomial("ordinateNumerator");
const denominator = polynomial("ordinateDenominator");
const relationMultiplier = polynomial("relationMultiplier");
const curveMultiplier = polynomial("curveMultiplier");
const rootMultiplier = polynomial("rootMultiplier");
const { A, B, s, z, v, r } = environment;
const sourceCurve = functions.freyValue.evaluate(A, B, s);
const targetCurve = functions.freyValue.evaluate(A, B, z);
const { add, sub, mul, scale, pow, constant } = algebra;

const left = mul(s, sub(pow(numerator, 2), scale(mul(pow(denominator, 2), targetCurve), 4)));
const right = add(
  add(mul(relationMultiplier, relation), mul(curveMultiplier, sub(pow(v, 2), sourceCurve))),
  mul(rootMultiplier, sub(pow(r, 2), constant(5))));
const residual = sub(left, right);
if (residual.size !== 0) throw new Error("Integral polynomial certificate failed");

const report = {
  source_commit: "ae3514785eba897e80c4cbbfb4bed6e8cbb53416",
  source_sha256: sourceSha,
  source_definitions_parsed: true,
  coefficient_ring: "Z[A,B,s,z,v,r]",
  residual_terms: residual.size,
  relation_multiplier_terms: relationMultiplier.size,
  curve_multiplier_terms: curveMultiplier.size,
  root_multiplier_terms: rootMultiplier.size,
  native_lean_status: "PENDING"
};

console.log(JSON.stringify(report, null, 2));
