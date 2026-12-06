"use strict";

// Enumerate every host extending the prescribed pivot link and passing its pivot quartets.
// Run with node verification/verify-quartet-optimum.js from the problem directory.
function combinations(values, count) {
  const result = [];
  function visit(start, chosen) {
    if (chosen.length === count) {
      result.push(chosen);
      return;
    }
    for (let i = start; i <= values.length - (count - chosen.length); i++)
      visit(i + 1, [...chosen, values[i]]);
  }
  visit(0, []);
  return result;
}

function checkOptimum(packet) {
  const vertices = [0,1,2,3,4,5,6];
  const pairs = new Set(packet.edges.map(e => e.join("")));
  const triples = combinations(vertices, 3);
  const quartets = combinations(vertices, 4);
  // The certificate enumerates triples by their largest vertex, then by their middle vertex.
  const free = packet.triples.filter(t => combinations(t, 2).filter(e => pairs.has(e.join(""))).length === 2);
  if (free.length !== 10 || new Set(free.map(t => t.join(""))).size !== 10) throw Error("free faces");
  const choice = new Map(free.map((t, i) => [t.join(""), i]));
  const rejected = [];
  const legal = count => count !== 1 && count !== 4;
  for (let mask = 0; mask < 1 << free.length; mask++) {
    const nonpivot = new Set();
    for (const t of triples) {
      const face = t.join("");
      const pivotFaces = combinations(t, 2).filter(e => pairs.has(e.join(""))).length;
      const bit = pivotFaces === 1 || (pivotFaces === 2 && ((mask >> choice.get(face)) & 1) === 1);
      if (!legal(pivotFaces + Number(bit))) throw Error("invalid pivot quartet");
      if (bit) nonpivot.add(face);
    }
    const violations = quartets.filter(q =>
      !legal(combinations(q, 3).filter(t => nonpivot.has(t.join(""))).length));
    rejected.push(violations.map(q => q.join("")));
  }
  const relevant = [...new Set(rejected.flat())].sort();
  if (relevant.length !== 15) throw Error("wrong quartet count");
  const full = (1 << relevant.length) - 1;
  const counts = Array(full + 1).fill(0);
  for (const violations of rejected) {
    const failureMask = violations.reduce((m,q) => m | (1 << relevant.indexOf(q)), 0);
    counts[full ^ failureMask]++;
  }
  // counts[T] becomes the number of hosts that pass every quartet chosen in T.
  for (let i = 0; i < relevant.length; i++) {
    const bit = 1 << i;
    for (let tested = 0; tested <= full; tested++)
      if ((tested & bit) === 0) counts[tested] += counts[tested | bit];
  }
  if (counts[0] !== 1024) throw Error("failed positive control");
  const histogram = {}, cores = [];
  for (let tested = 0; tested <= full; tested++) {
    if (counts[tested] !== 0) continue;
    const chosen = relevant.filter((q,i) => (tested & (1 << i)) !== 0);
    histogram[chosen.length] = (histogram[chosen.length] || 0) + 1;
    if (chosen.every(q => counts[tested ^ (1 << relevant.indexOf(q))] > 0)) cores.push(chosen);
  }

  const witnessMasks = [369,371,373,654,670,686,30,307,117,542,174,427];
  const required = [[7],[9],[10],[11],[13],[14],[2,5],[2,8],[5,8],[2,12],[5,12],[6,8,12]];
  const witnesses = witnessMasks.map((mask, i) => {
    const actual = rejected[mask];
    const expected = required[i].map(j => relevant[j]);
    if (actual.join() !== expected.join()) throw Error("wrong exact witness violations for " + mask);
    return {mask, violations: actual};
  });
  if (cores.length !== 5 || Math.min(...cores.map(t => t.length)) !== 9 ||
      histogram[9] !== 4) throw Error("wrong optimal test families");
  return {
    host_assignments: rejected.length, nonpivot_quartets: quartets.length,
    eligible_test_families_on_relevant_quartets: counts.length,
    always_legal_quartets: quartets.length - relevant.length,
    relevant_quartets: relevant, free_triples_in_mask_order: free.map(t => t.join("")),
    excluding_families_by_size_on_relevant_quartets: histogram,
    inclusion_minimal_excluding_families: cores, exact_lower_bound_witnesses: witnesses,
    minimum_tests: 9, optimal_families_of_all_35_quartets: histogram[9]
  };
}
if (require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const packet = JSON.parse(fs.readFileSync(path.join(__dirname, "clean-seven-obstruction.json"), "utf8"));
  process.stdout.write(JSON.stringify(checkOptimum(packet), null, 2) + "\n");
}
