"use strict";
const fs = require("node:fs");
const {loadSolver} = require("./load-minisat");
const {makeClearedMod8} = require("./cleared-mod8");
const [horizonText,frozenText,signingPath] = process.argv.slice(2);
if (horizonText === undefined) throw Error("Usage: node cleared-mod8-run.js HORIZON [FROZEN_DEGREE SIGNING_JSON]");
const horizon = Number(horizonText);
const fixedThrough = frozenText === undefined ? -1 : Number(frozenText);
const rows = signingPath === undefined ? undefined : JSON.parse(fs.readFileSync(signingPath,"utf8")).rows;
const start = Date.now();
const problem = makeClearedMod8(loadSolver(),horizon,{fixedThrough,rows});
const built = Date.now();
process.stderr.write(JSON.stringify({phase:"built",...problem.metadata,build_ms:built-start})+"\n");
const sat = Boolean(problem.solver.solve());
const done = Date.now();
const result = { ...problem.metadata, build_ms:built-start, solve_ms:done-built,
  satisfiable:sat, model:sat?problem.readModel():null, formal_unsat_proof_object:false };
problem.solver.delete();
process.stdout.write(JSON.stringify(result,null,2)+"\n");
