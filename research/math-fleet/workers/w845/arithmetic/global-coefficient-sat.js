"use strict";

function makeCircuit(solver) {
  const truth = solver.new_var() + 1;
  solver.add_clause([truth]);
  const cache = new Map();
  const counts = {variables: 1, clauses: 1, gates: 0};

  function variable() {
    counts.variables += 1;
    return solver.new_var() + 1;
  }

  function clause(literals) {
    const reduced = [];
    for (const literal of literals) {
      if (literal === truth) return;
      if (literal === -truth) continue;
      if (reduced.includes(-literal)) return;
      if (!reduced.includes(literal)) reduced.push(literal);
    }
    counts.clauses += 1;
    solver.add_clause(reduced);
  }

  function and(left, right) {
    if (left === -truth || right === -truth || left === -right) return -truth;
    if (left === truth) return right;
    if (right === truth || left === right) return left;
    if (left > right) [left, right] = [right, left];
    const key = "and," + left + "," + right;
    if (cache.has(key)) return cache.get(key);
    const result = variable();
    counts.gates += 1;
    clause([-result, left]);
    clause([-result, right]);
    clause([result, -left, -right]);
    cache.set(key, result);
    return result;
  }

  function xor(left, right) {
    if (left === -truth) return right;
    if (right === -truth) return left;
    if (left === truth) return -right;
    if (right === truth) return -left;
    if (left === right) return -truth;
    if (left === -right) return truth;
    const negate = (left < 0) !== (right < 0);
    left = Math.abs(left);
    right = Math.abs(right);
    if (left > right) [left, right] = [right, left];
    const key = "xor," + left + "," + right;
    let result = cache.get(key);
    if (result === undefined) {
      result = variable();
      counts.gates += 1;
      clause([-left, -right, -result]);
      clause([left, right, -result]);
      clause([left, -right, result]);
      clause([-left, right, result]);
      cache.set(key, result);
    }
    return negate ? -result : result;
  }

  function select(selector, whenTrue, whenFalse) {
    if (selector === truth) return whenTrue;
    if (selector === -truth) return whenFalse;
    if (whenTrue === whenFalse) return whenTrue;
    if (whenTrue === -whenFalse) return xor(selector, whenFalse);
    if (whenTrue === truth) return -and(-selector, -whenFalse);
    if (whenTrue === -truth) return and(-selector, whenFalse);
    if (whenFalse === truth) return -and(selector, -whenTrue);
    if (whenFalse === -truth) return and(selector, whenTrue);
    const key = "select," + selector + "," + whenTrue + "," + whenFalse;
    if (cache.has(key)) return cache.get(key);
    const result = variable();
    counts.gates += 1;
    clause([-selector, -whenTrue, result]);
    clause([-selector, whenTrue, -result]);
    clause([selector, -whenFalse, result]);
    clause([selector, whenFalse, -result]);
    cache.set(key, result);
    return result;
  }

  function add(left, right) {
    const result = [];
    let carry = -truth;
    for (let bit = 0; bit < left.length; bit += 1) {
      const difference = xor(left[bit], right[bit]);
      result.push(xor(difference, carry));
      if (bit + 1 < left.length) {
        carry = -and(-and(left[bit], right[bit]), -and(difference, carry));
      }
    }
    return result;
  }

  function equal(left, right) {
    clause([-left, right]);
    clause([left, -right]);
  }

  return {truth, counts, variable, clause, and, xor, select, add, equal};
}

function exactProduct(rows, horizon) {
  let coefficients = Array(horizon + 1).fill(0n);
  coefficients[0] = 1n;
  for (let weight = 1; weight <= 9; weight += 1) {
    const next = Array(horizon + 1).fill(0n);
    for (let index = 0; index * weight <= horizon; index += 1) {
      const sign = rows[weight - 1][index];
      if (sign !== 1 && sign !== -1) throw Error("invalid signing");
      for (let degree = index * weight; degree <= horizon; degree += 1) {
        next[degree] += BigInt(sign) * coefficients[degree - index * weight];
      }
    }
    coefficients = next;
  }
  return coefficients;
}

function decodeRows(rows) {
  if (!Array.isArray(rows) || rows.length !== 9) throw Error("exactly nine sign rows required");
  return rows.map((row, index) => {
    if (typeof row === "string") {
      if (!/^[+-]*$/.test(row)) throw Error("invalid sign word in row " + (index + 1));
      return [1, ...Array.from(row, sign => sign === "+" ? 1 : -1)];
    }
    if (!Array.isArray(row) || row[0] !== 1 || row.some(sign => sign !== 1 && sign !== -1)) {
      throw Error("numeric rows require constant one and signs in {-1,1}");
    }
    return row.slice();
  });
}

function buildProblem(Solver, options) {
  const horizon = options.horizon;
  const width = options.width;
  const frozenRows = options.rows === undefined ? undefined : decodeRows(options.rows);
  const fixedThrough = options.fixedThrough === undefined ? -1 : options.fixedThrough;
  if (!Number.isSafeInteger(horizon) || horizon < 1) throw Error("positive horizon required");
  if (!Number.isSafeInteger(fixedThrough) || fixedThrough < -1) throw Error("invalid frozen degree");
  if (!Number.isInteger(width) || width < 2 || width > 48) throw Error("width must be between 2 and 48");
  const solver = new Solver();
  const circuit = makeCircuit(solver);
  const {truth} = circuit;
  const zero = Array(width).fill(-truth);
  const one = zero.slice();
  one[0] = truth;
  const negativeOne = Array(width).fill(truth);
  const negativeCache = new WeakMap();
  negativeCache.set(zero, zero);
  negativeCache.set(one, negativeOne);
  negativeCache.set(negativeOne, one);

  function negative(word) {
    let result = negativeCache.get(word);
    if (result === undefined) {
      result = circuit.add(word.map(bit => -bit), one);
      negativeCache.set(word, result);
      negativeCache.set(result, word);
    }
    return result;
  }

  function signed(word, sign) {
    if (sign === truth) return word;
    if (sign === -truth) return negative(word);
    const inverse = negative(word);
    return word.map((bit, index) => circuit.select(sign, bit, inverse[index]));
  }

  const signs = [];
  const freeSigns = [];
  for (let weight = 1; weight <= 9; weight += 1) {
    const row = [truth];
    for (let index = 1; index * weight <= horizon; index += 1) {
      if (index * weight <= fixedThrough) {
        const value = frozenRows?.[weight - 1]?.[index];
        if (value !== 1 && value !== -1) throw Error("frozen signing is incomplete");
        if (weight === 1 && index === 1 && value !== 1) throw Error("frozen prefix is not normalized");
        row.push(value * truth);
      } else if (weight === 1 && index === 1) {
        row.push(truth);
      } else {
        const literal = circuit.variable();
        row.push(literal);
        freeSigns.push(literal);
      }
    }
    signs.push(row);
  }

  let coefficients = Array(horizon + 1).fill(zero);
  coefficients[0] = one;
  let bounds = Array(horizon + 1).fill(0n);
  bounds[0] = 1n;
  const stageSizes = [];
  for (let weight = 9; weight >= 1; weight -= 1) {
    const next = [];
    const nextBounds = [];
    for (let degree = 0; degree <= horizon; degree += 1) {
      let result = coefficients[degree];
      let bound = bounds[degree];
      for (let index = 1; index * weight <= degree; index += 1) {
        const previousDegree = degree - index * weight;
        if (bounds[previousDegree] === 0n) continue;
        result = circuit.add(result, signed(coefficients[previousDegree], signs[weight - 1][index]));
        bound += bounds[previousDegree];
      }
      next.push(result);
      nextBounds.push(bound);
    }
    coefficients = next;
    bounds = nextBounds;
    stageSizes.push({weight, ...circuit.counts});
  }

  for (let degree = 0; degree <= horizon; degree += 1) {
    const word = coefficients[degree];
    if (bounds[degree] % 2n === 0n) {
      for (const bit of word) circuit.clause([-bit]);
    } else {
      circuit.clause([word[0]]);
      for (let bit = 2; bit < width; bit += 1) circuit.equal(word[bit], word[1]);
    }
  }

  function readModel() {
    const model = solver.get_model();
    function bitValue(literal) {
      const value = model[Math.abs(literal) - 1];
      return literal > 0 ? value === 1 : value === 0;
    }
    const rows = signs.map(row => row.map(literal => bitValue(literal) ? 1 : -1));
    const exact = exactProduct(rows, horizon);
    const modulus = 1n << BigInt(width);
    let firstFailure = null;
    let maximumAbsoluteCoefficient = 0n;
    for (let degree = 0; degree <= horizon; degree += 1) {
      const residue = ((exact[degree] % modulus) + modulus) % modulus;
      let encoded = 0n;
      for (let bit = 0; bit < width; bit += 1) {
        if (bitValue(coefficients[degree][bit])) encoded |= 1n << BigInt(bit);
      }
      if (encoded !== residue) throw Error("circuit coefficient mismatch at " + degree);
      if (residue !== 0n && residue !== 1n && residue !== modulus - 1n) {
        throw Error("model does not satisfy modular flatness at " + degree);
      }
      const absolute = exact[degree] < 0n ? -exact[degree] : exact[degree];
      if (absolute > maximumAbsoluteCoefficient) maximumAbsoluteCoefficient = absolute;
      if (absolute > 1n && firstFailure === null) firstFailure = degree;
    }
    return {
      horizon, width, fixedThrough, rows,
      coefficients: exact.map(String),
      flat: firstFailure === null,
      first_failure: firstFailure,
      maximum_absolute_coefficient: String(maximumAbsoluteCoefficient),
      maximum_unsigned_bound: String(bounds[horizon])
    };
  }

  return {
    solver, circuit, signs, freeSigns, coefficients, bounds, stageSizes, readModel,
    metadata: {horizon, width, fixedThrough, freeSigns: freeSigns.length, ...circuit.counts}
  };
}

module.exports = {makeCircuit, exactProduct, decodeRows, buildProblem};
