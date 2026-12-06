"use strict";

const fs = require("node:fs");
const {loadSolver} = require("./load-minisat");
const { buildProblem } = require("./global-coefficient-sat");

const [horizonText, widthText, frozenText, signingFile] = process.argv.slice(2);
if (horizonText === undefined || widthText === undefined) {
  throw Error("Usage: node global-sat-run.js HORIZON WIDTH [FROZEN_DEGREE SIGNING_JSON]");
}
const horizon = Number(horizonText);
const width = Number(widthText);
const fixedThrough = frozenText === undefined ? -1 : Number(frozenText);
const rows = signingFile === undefined ? undefined : JSON.parse(fs.readFileSync(signingFile, "utf8")).rows;
const Solver = loadSolver();
const started = Date.now();
const problem = buildProblem(Solver, { horizon, width, fixedThrough, rows });
const built = Date.now();
const satisfiable = problem.solver.solve();
const finished = Date.now();
const result = {
  ...problem.metadata,
  build_ms: built - started,
  solve_ms: finished - built,
  satisfiable: Boolean(satisfiable),
  model: satisfiable ? problem.readModel() : null,
  interpretation: "The constraints require modular flatness. Every returned signing is separately checked with exact integer convolution."
};
problem.solver.delete();
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
