"use strict";

const {decodeRows, exactProduct} = require("./global-coefficient-sat");

function expandFrozenProduct(options) {
  const horizon = options.horizon;
  const fixedThrough = options.fixedThrough;
  const frozenRows = options.rows === undefined ? undefined : decodeRows(options.rows);
  if (!Number.isSafeInteger(horizon) || horizon < 1) throw Error("positive integer horizon required");
  if (!Number.isSafeInteger(fixedThrough) || fixedThrough < -1) throw Error("invalid frozen degree");

  const variables = [];
  const rows = [];
  for (let weight = 1; weight <= 9; weight += 1) {
    const row = [{constant: 1n}];
    for (let index = 1; index * weight <= horizon; index += 1) {
      if (index * weight <= fixedThrough) {
        const sign = frozenRows?.[weight - 1]?.[index];
        if (sign !== -1 && sign !== 1) throw Error("frozen signing is incomplete");
        if (weight === 1 && index === 1 && sign !== 1) throw Error("frozen prefix is not normalized");
        row.push({constant: BigInt(sign)});
      } else if (weight === 1 && index === 1) {
        row.push({constant: 1n});
      } else {
        const id = variables.length;
        variables.push({id, weight, index, degree: index * weight});
        row.push({variable: id});
      }
    }
    rows.push(row);
  }

  let coefficients = Array.from({length: horizon + 1}, () => new Map());
  coefficients[0].set("", 1n);
  const stages = [];
  for (let weight = 1; weight <= 9; weight += 1) {
    const next = Array.from({length: horizon + 1}, () => new Map());
    for (let index = 0; index * weight <= horizon; index += 1) {
      const term = rows[weight - 1][index];
      for (let degree = index * weight; degree <= horizon; degree += 1) {
        for (const [monomial, coefficient] of coefficients[degree - index * weight]) {
          const key = term.variable === undefined ? monomial :
            (monomial === "" ? String(term.variable) : monomial + "," + term.variable);
          const value = term.variable === undefined ? coefficient * term.constant : coefficient;
          const sum = (next[degree].get(key) || 0n) + value;
          if (sum === 0n) next[degree].delete(key);
          else next[degree].set(key, sum);
        }
      }
    }
    coefficients = next;
    stages.push({weight, terms: coefficients.reduce((sum, map) => sum + map.size, 0)});
  }

  function reconstruct(signValues) {
    if (signValues.length !== variables.length || signValues.some(sign => sign !== -1 && sign !== 1)) {
      throw Error("one valid sign required per variable");
    }
    return rows.map(row => row.map(term =>
      term.variable === undefined ? Number(term.constant) : signValues[term.variable]));
  }

  function evaluate(signValues) {
    return coefficients.map(polynomial => {
      let result = 0n;
      for (const [monomial, coefficient] of polynomial) {
        let sign = 1n;
        if (monomial !== "") {
          for (const variable of monomial.split(",")) sign *= BigInt(signValues[Number(variable)]);
        }
        result += coefficient * sign;
      }
      return result;
    });
  }

  function checkModel(signValues) {
    const signing = reconstruct(signValues);
    const expanded = evaluate(signValues);
    const direct = exactProduct(signing, horizon);
    if (expanded.some((value, degree) => value !== direct[degree])) throw Error("polynomial replay mismatch");
    return {
      rows: signing,
      coefficients: direct.map(String),
      flat: direct.every(value => value >= -1n && value <= 1n),
      first_failure: direct.findIndex(value => value < -1n || value > 1n)
    };
  }

  return {horizon, fixedThrough, variables, rows, coefficients, stages, reconstruct, evaluate, checkModel};
}

module.exports = {expandFrozenProduct};
