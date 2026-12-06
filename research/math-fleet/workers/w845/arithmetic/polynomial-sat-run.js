"use strict";
const fs = require("node:fs");
const {loadSolver} = require("./load-minisat");
const {buildPolynomialProblem} = require("./polynomial-sat");
const [horizonText, frozenText, signingFile] = process.argv.slice(2);
if (horizonText === undefined || frozenText === undefined) {
  throw Error("Usage: node polynomial-sat-run.js HORIZON FROZEN_DEGREE [SIGNING_JSON]");
}
const horizon = Number(horizonText);
const fixedThrough = Number(frozenText);
const rows = signingFile === undefined ? undefined : JSON.parse(fs.readFileSync(signingFile, "utf8")).rows;
const Solver = loadSolver();
const started = Date.now();
const problem = buildPolynomialProblem(Solver, {horizon, fixedThrough, rows});
const built = Date.now();
process.stderr.write(JSON.stringify({phase: "built", ...problem.metadata}) + "\n");
const satisfiable = Boolean(problem.solver.solve());
const done = Date.now();
const result = {
  ...problem.metadata,
  build_ms: built - started,
  solve_ms: done - built,
  satisfiable,
  model: satisfiable ? problem.readModel() : null,
  formal_unsat_proof_object: false
};
problem.solver.delete();
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
