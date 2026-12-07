const fs = require("fs");
const path = require("path");
const api = require("./boolean-template.js");
const { runControls } = require("./controls.js");
const { runExtendedControls } = require("./controls-extended.js");
const { deadlineControl } = require("./deadline-control.js");
const { createBudgetedEngine } = require("./budget-engine.js");
const { checkExactRows } = require("./controls-exact-rows.js");
const profiles = require("./profiles.json").concat(require("./e127-b-profiles.json"));
const engineSource = fs.readFileSync(path.join(__dirname, "vendor/minisat.js"), "utf8");

const selected = process.argv[2] || "controls";
const budget = Number(process.argv[3] || "30000");
if (!Number.isFinite(budget) || budget <= 0) throw Error("Expected a positive millisecond budget");
const output = [];
const createMiniSat = createBudgetedEngine(engineSource, budget, output);
const started = Date.now();
let result;
try {
  if (selected === "controls") {
    result = runExtendedControls(api, createMiniSat, runControls);
    result.exactRowControls = checkExactRows(api, createMiniSat, result.base.cyclic);
    result.deadlineControl = deadlineControl(createBudgetedEngine, engineSource);
  } else {
    const profile = profiles.find(entry => entry.id === selected);
    if (!profile) throw Error("Unknown profile " + selected);
    result = api.runTemplate(profile, createMiniSat);
    result.status = result.satisfiable ? "SAT" : "UNSAT";
  }
} catch (error) {
  if (error.code !== "MINISAT_DISCOVERY_BUDGET") throw error;
  result = { profile: selected, status: "budget reached", satisfiable: null };
}
result.elapsedMilliseconds = Date.now() - started;
result.completedUtc = new Date().toISOString();
result.engineCounters = createMiniSat.counters;
result.engineLog = output;
console.log(JSON.stringify(result, null, 2));
