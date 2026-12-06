"use strict";

// Run beside global-coefficient-sat.js and global-sat-calibration.json with
// node audit-global-coefficient-sat.js. This checker does not call a SAT solver.
// It reconstructs the uniquely forced outputs directly from the emitted clauses.
class ClauseRecorder {
  constructor() {
    this.clauses = [];
    this.n = 0;
  }
  new_var() { return this.n++; }
  add_clause(clause) { this.clauses.push(clause.slice()); }
  get_model() { return Array.from(this.values.slice(1)); }
}

function indexGateClauses(recorder, numberOfInputs, gateClauseCount) {
  recorder.inputs = numberOfInputs;
  recorder.boundary = gateClauseCount;
  recorder.values = new Uint8Array(recorder.n + 1);
  recorder.values[1] = 1;
  recorder.byOutput = Array.from({length: recorder.n + 1}, () => []);
  const clauses = recorder.clauses.slice(0, gateClauseCount);
  if (JSON.stringify(clauses[0]) !== "[1]") throw Error("missing constant unit clause");
  for (const clause of clauses.slice(1)) {
    const highest = Math.max(...clause.map(Math.abs));
    if (highest <= numberOfInputs + 1) throw Error("unexpected gate clause on inputs alone");
    recorder.byOutput[highest].push(clause);
  }
}

function evaluateClauseDefinitions(recorder, assignment) {
  const values = recorder.values;
  function value(lit) { return lit > 0 ? values[lit] : 1 - values[-lit]; }
  assignment.forEach((bit, i) => { values[i + 2] = bit ? 1 : 0; });
  for (let output = recorder.inputs + 2; output <= recorder.n; output++) {
    let canBeZero = true;
    let canBeOne = true;
    for (const clause of recorder.byOutput[output]) {
      if (clause.some(lit => Math.abs(lit) !== output && value(lit))) continue;
      if (clause.includes(output)) canBeZero = false;
      else if (clause.includes(-output)) canBeOne = false;
      else throw Error("gate output absent from clause");
    }
    if (canBeZero === canBeOne) throw Error("gate does not force a unique bit: " + output);
    values[output] = canBeOne ? 1 : 0;
  }
  return value;
}

function auditBooleanGates(makeCircuit) {
  const recorder = new ClauseRecorder();
  const gates = makeCircuit(recorder);
  const inputs = [gates.variable(), gates.variable(), gates.variable()];
  const choices = [gates.truth, -gates.truth, ...inputs.flatMap(x => [x, -x])];
  const tests = [];
  for (const left of choices) for (const right of choices) {
    tests.push([gates.and(left, right), v => v(left) && v(right)]);
    tests.push([gates.xor(left, right), v => v(left) ^ v(right)]);
    for (const selector of choices) {
      tests.push([gates.select(selector, left, right),
        v => v(selector) ? v(left) : v(right)]);
    }
  }
  indexGateClauses(recorder, 3, recorder.clauses.length);
  for (let mask = 0; mask < 8; mask++) {
    const value = evaluateClauseDefinitions(recorder, inputs.map((_, i) => (mask >> i) & 1));
    for (const [output, expected] of tests) {
      if (value(output) !== Number(expected(value))) throw Error("Boolean truth table mismatch");
    }
  }
  return {output_checks: 8 * tests.length, allocated_gates: gates.counts.gates};
}

// Extract each coefficient separately by its ordinary integer convolution
// formula, multiplying rows in increasing weight order.
function directProduct(rows, horizon) {
  let coefficients = Array(horizon + 1).fill(0n);
  coefficients[0] = 1n;
  for (let weight = 1; weight <= 9; weight++) {
    const previous = coefficients;
    coefficients = previous.map((_, degree) => {
      let sum = 0n;
      for (let j = 0; weight * j <= degree; j++) {
        sum += BigInt(rows[weight - 1][j]) * previous[degree - weight * j];
      }
      return sum;
    });
  }
  return coefficients;
}

function auditProjection(buildProblem, horizon, width) {
  const p = buildProblem(ClauseRecorder, {horizon, width});
  const recorder = p.solver;
  const free = p.freeSigns.length;
  indexGateClauses(recorder, free, p.stageSizes.at(-1).clauses);
  const flatClauses = recorder.clauses.slice(recorder.boundary);
  const modulus = 1n << BigInt(width);
  const exhaustive = horizon <= 5 || (horizon === 6 && width === 3);
  const samples = exhaustive ? 2 ** free : 32;
  let rng = 928321;
  let modularCount = 0;
  let exactCount = 0;
  for (let sample = 0; sample < samples; sample++) {
    const inputs = Array.from({length: free}, (_, j) => {
      if (exhaustive) return (sample >> j) & 1;
      rng = (Math.imul(rng, 1664525) + 1013904223) >>> 0;
      return rng >>> 31;
    });
    const value = evaluateClauseDefinitions(recorder, inputs);
    const signs = p.signs.map(row => row.map(lit => value(lit) ? 1 : -1));
    const integers = directProduct(signs, horizon);
    const residues = integers.map(x => ((x % modulus) + modulus) % modulus);
    for (let degree = 0; degree <= horizon; degree++) {
      let encoded = 0n;
      for (let bit = width - 1; bit >= 0; bit--) {
        encoded = 2n * encoded + BigInt(value(p.coefficients[degree][bit]));
      }
      if (encoded !== residues[degree]) throw Error("convolution residue mismatch");
    }
    const modularFlat = residues.every(x => x === 0n || x === 1n || x === modulus - 1n);
    const exactFlat = integers.every(x => -1n <= x && x <= 1n);
    const satisfies = flatClauses.every(clause => clause.some(lit => value(lit)));
    if (satisfies !== modularFlat) throw Error("coefficient flatness clauses mismatch");
    if (exactFlat) exactCount++;
    if (satisfies) {
      const model = p.readModel();
      if (model.flat !== exactFlat || JSON.stringify(model.rows) !== JSON.stringify(signs)
          || !model.coefficients.every((x, i) => x === String(integers[i]))) {
        throw Error("decoded model mismatch");
      }
      modularCount++;
    }
  }
  return {horizon, width, exhaustive, samples, modular_flat: modularCount, exact_flat: exactCount};
}

function auditCircuit(api, calibration) {
  const truth_tables = auditBooleanGates(api.makeCircuit);
  const projections = [];
  for (const h of [1, 2, 3, 4, 5, 6, 7, 11, 18, 31]) {
    for (const w of [2, 3, 6, 16]) projections.push(auditProjection(api.buildProblem, h, w));
  }
  const stable = projections.filter(r => r.width === 3 && r.horizon <= 6);
  if (JSON.stringify(stable.map(r => r.exact_flat)) !== "[1,2,6,30,80,634]"
      || stable.at(-1).modular_flat !== 680) throw Error("exact count regression");
  const assignment_checks = projections.reduce((sum, r) => sum + r.samples, 0);
  const saved_models = calibration.known.filter(r => r.model).map(r => {
    const model = r.model;
    const integers = directProduct(model.rows, model.horizon);
    if (integers.length !== model.coefficients.length ||
        !integers.every((x, i) => String(x) === model.coefficients[i] && -1n <= x && x <= 1n)) {
      throw Error("saved model mismatch");
    }
    return {horizon: model.horizon, fixed_through: model.fixedThrough, coefficients: integers.length};
  });
  return {truth_tables, assignment_checks, saved_models, projections};
}

module.exports = {auditCircuit};
if (require.main === module) {
  const api = require("./global-coefficient-sat.js");
  const calibration = require("./global-sat-calibration.json");
  process.stdout.write(JSON.stringify(auditCircuit(api, calibration), null, 2) + "\n");
}
