"use strict";

const {makeCircuit, decodeRows, exactProduct} = require("./global-coefficient-sat");

function buildModularSubsetProblem(Solver, options) {
  const horizon = options.horizon;
  const width = options.width;
  const fixedThrough = options.fixedThrough === undefined ? -1 : options.fixedThrough;
  if (!Number.isSafeInteger(horizon) || horizon < 1) throw Error("positive integer horizon required");
  if (!Number.isSafeInteger(width) || width < 2 || width > 16) throw Error("width must be between 2 and 16");
  if (!Number.isSafeInteger(fixedThrough) || fixedThrough < -1) throw Error("invalid frozen degree");
  const frozenRows = options.rows === undefined ? undefined : decodeRows(options.rows);
  const solver = new Solver();
  const circuit = makeCircuit(solver);
  const {truth} = circuit;
  const signs = [];
  const freeSigns = [];
  for (let weight = 1; weight <= 9; weight++) {
    const row = [truth];
    for (let j = 1; j * weight <= horizon; j++) {
      if (j * weight <= fixedThrough) {
        const value = frozenRows?.[weight - 1]?.[j];
        if (value !== 1 && value !== -1) throw Error("frozen signing is incomplete");
        if (weight === 1 && j === 1 && value !== 1) throw Error("frozen prefix is not normalized");
        row.push(value * truth);
      } else if (weight === 1 && j === 1) {
        row.push(truth);
      } else {
        const variable = circuit.variable();
        row.push(variable);
        freeSigns.push(variable);
      }
    }
    signs.push(row);
  }

  // Keep one list of Boolean summands per binary place and output degree.
  // An all-plus baseline and the one-row and two-row corrections suffice
  // modulo eight. The same construction includes higher subsets when needed.
  const bins = Array.from({length: horizon + 1}, () =>
    Array.from({length: width}, () => []));
  const modulus = 2 ** width;
  const weights = Array.from({length: 9}, (_, i) => i + 1);
  const binSizes = new Map();
  function complementCounts(mask) {
    const count = Array(horizon + 1).fill(0);
    count[0] = 1;
    for (const k of weights) {
      if (mask & (1 << (k - 1))) continue;
      for (let n = k; n <= horizon; n++) count[n] = (count[n] + count[n - k]) % modulus;
    }
    return count;
  }
  const allPlus = complementCounts(0);
  function deposit(degree, coefficient, literal) {
    if (literal === -truth) return;
    const residue = ((coefficient % modulus) + modulus) % modulus;
    for (let bit = 0; bit < width; bit++) {
      if ((residue >> bit) & 1) bins[degree][bit].push(literal);
    }
  }
  for (let n = 0; n <= horizon; n++) deposit(n, allPlus[n], truth);

  function addSubset(mask, subset) {
    const size = subset.length;
    const counts = complementCounts(mask);
    const factor = (-2) ** size;
    let deposited = 0;
    function chooseRow(i, degree, literal) {
      if (i === size) {
        for (let n = degree; n <= horizon; n++) {
          if ((factor * counts[n - degree]) % modulus !== 0) {
            deposit(n, factor * counts[n - degree], literal);
            deposited++;
          }
        }
        return;
      }
      const k = subset[i];
      for (let j = 1; degree + k * j <= horizon; j++) {
        // The indicator g_(k,j) is one exactly when the original sign is negative.
        const negative = -signs[k - 1][j];
        if (negative !== -truth) chooseRow(i + 1, degree + k * j, circuit.and(literal, negative));
      }
    }
    chooseRow(0, 0, truth);
    binSizes.set(size, (binSizes.get(size) || 0) + deposited);
  }

  function subsets(start, mask, chosen) {
    if (chosen.length) addSubset(mask, chosen);
    if (chosen.length + 1 >= width) return;
    for (let k = start; k <= 9; k++) subsets(k + 1, mask | (1 << (k - 1)), [...chosen, k]);
  }
  subsets(1, 0, []);

  function reducePlace(terms, carryTerms) {
    // Balanced pair cancellations keep a bit and its complement from
    // requiring an adder gate. Each duplicate pair contributes one carry.
    const counts = new Map();
    for (const lit of terms) counts.set(lit, (counts.get(lit) || 0) + 1);
    const reduced = [];
    const processed = new Set();
    for (const literal of counts.keys()) {
      const v = Math.abs(literal);
      if (processed.has(v)) continue;
      processed.add(v);
      let positives = counts.get(v) || 0;
      let negatives = counts.get(-v) || 0;
      const complements = Math.min(positives, negatives);
      if (complements) {
        positives -= complements;
        negatives -= complements;
        for (let i = 0; i < complements; i++) reduced.push(truth);
      }
      if (carryTerms) {
        for (let i = 0; i < Math.floor(positives / 2); i++) carryTerms.push(v);
        for (let i = 0; i < Math.floor(negatives / 2); i++) carryTerms.push(-v);
      }
      if (positives % 2) reduced.push(v);
      if (negatives % 2) reduced.push(-v);
    }
    let work = reduced;
    while (work.length > 2) {
      const next = [];
      for (let i = 0; i < work.length; i += 3) {
        if (i + 2 >= work.length) {
          next.push(...work.slice(i));
          break;
        }
        const a = work[i], b = work[i + 1], c = work[i + 2];
        const ab = circuit.xor(a, b);
        next.push(circuit.xor(ab, c));
        if (carryTerms) {
          const carry = -circuit.and(-circuit.and(a, b), -circuit.and(ab, c));
          carryTerms.push(carry);
        }
      }
      work = next;
    }
    if (work.length === 0) return -truth;
    if (work.length === 1) return work[0];
    if (carryTerms) carryTerms.push(circuit.and(work[0], work[1]));
    return circuit.xor(work[0], work[1]);
  }

  const coefficients = [];
  for (let n = 0; n <= horizon; n++) {
    const word = [];
    for (let bit = 0; bit < width; bit++) {
      word.push(reducePlace(bins[n][bit], bit + 1 < width ? bins[n][bit + 1] : null));
    }
    coefficients.push(word);
    if (allPlus[n] % 2 === 0) {
      for (const literal of word) circuit.clause([-literal]);
    } else {
      circuit.clause([word[0]]);
      for (let bit = 2; bit < width; bit++) circuit.equal(word[bit], word[1]);
    }
  }

  function readModel() {
    const model = solver.get_model();
    function value(literal) {
      return literal > 0 ? model[literal-1] === 1 : model[-literal-1] === 0;
    }
    const rows = signs.map(row => row.map(lit => value(lit) ? 1 : -1));
    const product = exactProduct(rows, horizon);
    const bigModulus = BigInt(modulus);
    let firstFailure = null;
    for (let n = 0; n <= horizon; n++) {
      const residue = ((product[n] % bigModulus) + bigModulus) % bigModulus;
      let encoded = 0n;
      for (let bit = 0; bit < width; bit++) {
        if (value(coefficients[n][bit])) encoded |= 1n << BigInt(bit);
      }
      if (encoded !== residue) throw Error("subset coefficient mismatch");
      if (residue !== 0n && residue !== 1n && residue !== bigModulus - 1n) throw Error("non-flat modular model");
      if (firstFailure === null && (product[n] > 1n || product[n] < -1n)) firstFailure = n;
    }
    return {rows, flat:firstFailure === null, first_failure:firstFailure, coefficients:product.map(String)};
  }
  return {solver, circuit, signs, freeSigns, coefficients, readModel,
    metadata:{horizon,width,fixedThrough,free_signs:freeSigns.length,...circuit.counts,
      deposited_terms_by_subset_size:Object.fromEntries(binSizes)}};
}

module.exports = {buildModularSubsetProblem};
