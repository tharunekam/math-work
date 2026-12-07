/* Deadline adapter for an unmodified asm.js MiniSat source.
 * All mathematical library calls retain their original numeric result.
 * Reaching the deadline throws an explicit unknown-result exception.
 */
function createBudgetedEngine(source, milliseconds, output) {
  let deadline = Infinity;
  const counters = { mathCalls: 0, models: 0 };
  const guardedMath = Object.create(Math);
  for (const name of Object.getOwnPropertyNames(Math)) {
    if (typeof Math[name] !== "function") continue;
    const original = Math[name];
    guardedMath[name] = function (...args) {
      counters.mathCalls++;
      if (Date.now() >= deadline) {
        const error = new Error("MiniSat discovery budget reached");
        error.code = "MINISAT_DISCOVERY_BUDGET";
        throw error;
      }
      return original(...args);
    };
  }
  const module = { exports: {} };
  new Function("module", "console", "Math", source)(
    module, { log: (...args) => output.push(args.join(" ")) }, guardedMath);
  const create = function () {
    counters.models++;
    deadline = Date.now() + milliseconds;
    return module.exports();
  };
  create.counters = counters;
  return create;
}
module.exports = { createBudgetedEngine };
