function deadlineControl(createBudgetedEngine, engineSource) {
  const output = [];
  const create = createBudgetedEngine(engineSource, 50, output);
  const started = Date.now();
  let result;
  try {
    const C = create();
    C._createTheSolver();
    C._ensureVar(13 * 12);
    function add(terms) {
      const stack = C.Runtime.stackSave();
      try {
        const pointer = C.allocate((terms.length + 1) * 4, "i32", C.ALLOC_STACK);
        terms.forEach((term, i) => C.setValue(pointer + 4 * i, term, "i32"));
        C.setValue(pointer + 4 * terms.length, 0, "i32");
        C._addClause(pointer);
      } finally {
        C.Runtime.stackRestore(stack);
      }
    }
    for (let pigeon = 0; pigeon < 13; pigeon++) {
      add(Array.from({ length: 12 }, (_, hole) => 1 + pigeon * 12 + hole));
    }
    for (let hole = 0; hole < 12; hole++) {
      for (let a = 0; a < 13; a++) {
        for (let b = a + 1; b < 13; b++) {
          add([-(1 + a * 12 + hole), -(1 + b * 12 + hole)]);
        }
      }
    }
    result = { status: "completed", satisfiable: Boolean(C._solve()) };
  } catch (error) {
    if (error.code !== "MINISAT_DISCOVERY_BUDGET") throw error;
    result = { status: "budget reached", satisfiable: null };
  }
  result.elapsedMilliseconds = Date.now() - started;
  result.counters = create.counters;
  result.output = output;
  if (result.status !== "budget reached") throw Error("Expected the discovery-budget control to interrupt");
  return result;
}
module.exports = { deadlineControl };
