const { buildTemplate, inspectWitness, runTemplate } = require("./boolean-template.js");
const { runControls } = require("./controls.js");
const createMiniSat = require("./vendor/minisat.js");
const profiles = require("./profiles.json");

const selected = process.argv[2] || "controls";
const started = Date.now();
let result;
if (selected === "controls") {
  result = runControls({ buildTemplate, inspectWitness, runTemplate }, createMiniSat);
} else {
  const profile = profiles.find(entry => entry.id === selected);
  if (!profile) throw Error("Unknown profile " + selected);
  result = runTemplate(profile, createMiniSat);
}
result.elapsedMilliseconds = Date.now() - started;
result.completedUtc = new Date().toISOString();
console.log(JSON.stringify(result, null, 2));
