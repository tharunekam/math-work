"use strict";

// Run from the problem directory with node verification/verify-seven-core.js.
function certify(packet) {
  const core = ["0126","0136","0234","0246","0346","1235","1236","1256","1356"];
  const free = ["024","034","125","135","026","036","126","136"];
  const edges = new Set(packet.edges.map(pair => pair.join("")));
  function faces(q) {
    return [...q].map((_, i) => q.slice(0, i) + q.slice(i + 1));
  }
  const forced = new Map();
  const used = new Set(core.flatMap(faces));
  for (const triple of used) {
    const count = faces(triple).filter(pair => edges.has(pair)).length;
    if (count !== 2) forced.set(triple, Number(count === 1));
  }
  if (used.size !== 22 || forced.size !== 14 ||
      [...used].some(t => !forced.has(t) && !free.includes(t)) ||
      free.some(t => !used.has(t) || forced.has(t))) throw Error("wrong pivot reduction");
  const successes = Array(9).fill(0);
  const examples = Array(9).fill(null);
  for (let mask = 0; mask < (1 << free.length); mask++) {
    function bit(triple) {
      return forced.has(triple) ? forced.get(triple) : (mask >> free.indexOf(triple)) & 1;
    }
    const failures = [];
    for (const [i, q] of core.entries()) {
      const count = faces(q).reduce((sum, triple) => sum + bit(triple), 0);
      if (count === 1 || count === 4) failures.push(i);
    }
    if (failures.length === 0) throw Error("satisfying assignment " + mask);
    if (failures.length === 1) {
      const i = failures[0];
      successes[i]++;
      if (examples[i] === null) examples[i] = mask;
    }
  }
  if (successes.some(count => count === 0)) throw Error("redundant quartet");
  return {
    quartet_order: core, free_triple_order: free, forced_faces: Object.fromEntries([...forced].sort()),
    assignments_checked: 1 << free.length, satisfying_assignments: 0,
    satisfying_after_omitting_one_quartet: successes,
    first_mask_after_omitting_one_quartet: examples
  };
}
if (require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const packet = JSON.parse(fs.readFileSync(path.join(__dirname, "clean-seven-obstruction.json"), "utf8"));
  process.stdout.write(JSON.stringify(certify(packet), null, 2) + "\n");
}
