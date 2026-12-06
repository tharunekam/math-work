"use strict";
const fs = require("node:fs");
const path = require("node:path");

function loadSolver() {
  const source = fs.readFileSync(path.join(__dirname, "vendor", "minisolvers.js"), "utf8");
  const memoryDefault = "var I=i.INITIAL_MEMORY||16777216;";
  if (source.split(memoryDefault).length !== 3) throw Error("Unexpected pinned solver memory configuration");
  const configured = source.split(memoryDefault).join("var I=i.INITIAL_MEMORY||134217728;");
  const api = {};
  new Function("exports", "module", "require", "process", "console", configured)(
    api, {exports: api}, () => {throw Error("External module loading is disabled");},
    undefined, {log() {}, warn() {}, error() {}}
  );
  return api.MinisatSolver;
}

module.exports = {loadSolver};
