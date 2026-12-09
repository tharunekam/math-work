// Exercise every greedy choice, including both orientations of a mismatched pair.
const vertices = [0, 1, 2, 3];
const arcs = vertices.flatMap(x => vertices.filter(y => y !== x).map(y => [x, y]));
let completedMatchings = 0;
let directedRelations = 0;
for (let bits = 0; bits < 2 ** arcs.length; bits++) {
  const errors = arcs.filter((_, index) => (bits & (1 << index)) !== 0);
  function checkRemaining(available, pairs) {
    const choices = errors.filter(([x, y]) => available.includes(x) && available.includes(y));
    if (choices.length > 0) {
      for (const [x, y] of choices) {
        checkRemaining(available.filter(v => v !== x && v !== y), [...pairs, [x, y]]);
      }
      return;
    }
    const endpoints = pairs.flat();
    if (new Set(endpoints).size !== 2 * pairs.length) throw Error("Repeated endpoint");
    if (available.length + 2 * pairs.length !== vertices.length) throw Error("Cardinality");
    if (errors.some(([x, y]) => !endpoints.includes(x) && !endpoints.includes(y))) {
      throw Error("Uncovered error");
    }
    completedMatchings++;
  }
  checkRemaining(vertices, []);
  directedRelations++;
}
if (directedRelations !== 4096) throw Error("Incomplete enumeration");
console.log(JSON.stringify({directedRelations, completedMatchings}));
