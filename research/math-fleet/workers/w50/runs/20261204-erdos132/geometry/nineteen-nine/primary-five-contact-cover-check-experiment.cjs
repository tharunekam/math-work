'use strict';
const {graphOrbits, coverAtMost} = require('./diameter-blocks.cjs');
const {primaryFiveContactCover} = require('./primary-five-contact-cover-experiment.cjs');
const fixtures = [{"i":747,"edges":11,"L":8,"pairs":[[0,7],[1,6],[1,8],[2,9],[3,7],[4,9],[4,11],[6,11]]},{"i":748,"edges":11,"L":7,"pairs":[[0,7],[1,6],[2,7],[2,9],[4,9],[4,11],[6,11]]},{"i":752,"edges":11,"L":9,"pairs":[[0,7],[1,6],[1,9],[2,7],[2,10],[3,8],[4,9],[4,11],[6,11]]},{"i":753,"edges":11,"L":8,"pairs":[[0,7],[1,6],[1,8],[2,10],[3,8],[4,9],[4,11],[6,11]]},{"i":755,"edges":11,"L":9,"pairs":[[0,7],[1,6],[1,9],[2,7],[3,8],[3,10],[4,11],[5,9],[6,11]]},{"i":756,"edges":11,"L":10,"pairs":[[0,7],[1,6],[1,8],[2,9],[3,7],[3,10],[4,8],[4,11],[5,9],[6,11]]},{"i":760,"edges":11,"L":9,"pairs":[[0,7],[1,6],[2,7],[2,9],[3,10],[4,8],[4,11],[5,9],[6,11]]},{"i":768,"edges":11,"L":9,"pairs":[[0,4],[0,7],[1,6],[1,9],[2,7],[3,8],[3,10],[5,10],[6,11]]},{"i":769,"edges":11,"L":10,"pairs":[[0,4],[0,7],[1,6],[1,8],[2,9],[3,7],[3,10],[4,8],[5,10],[6,11]]},{"i":774,"edges":11,"L":11,"pairs":[[0,4],[0,7],[1,6],[1,9],[2,7],[2,10],[3,8],[3,11],[4,9],[5,10],[6,11]]}];

function run() {
  const graphs = graphOrbits(12, 9, 11);
  const rows = [];
  let covers = 0, oracleChecks = 0, exactChecks = 0, relaxedChecks = 0;
  for (const fixture of fixtures) {
    const check = primaryFiveContactCover(12, graphs[fixture.i]);
    const {pairs, common, exceptional, selections} = check.model;
    const candidates = fixture.pairs.map(([a, b]) =>
      pairs.findIndex(([c, d]) => a === c && b === d));
    const diameterIndices = new Set(graphs[fixture.i].map(([a, b]) =>
      pairs.findIndex(([c, d]) => a === c && b === d)));
    const counts = {i: fixture.i, longestMasks: 0, profiles: 0, retained: 0, rejected: 0};
    function fullEdges(longest, selection) {
      const edges = [...graphs[fixture.i], ...longest.map(edge => pairs[edge])];
      selection.forEach((choice, offset) => {
        for (const pin of pairs[common[choice].edge]) edges.push([12 + offset, pin]);
      });
      exceptional.forEach((pair, offset) => {
        for (const pin of pair) edges.push([17 + offset, pin]);
      });
      edges.push([17, 18]);
      return edges;
    }
    for (let mask = 0; mask < 1 << candidates.length; mask++) {
      const longest = candidates.filter((_, index) => mask & (1 << index));
      if (longest.length !== 5) continue;
      counts.longestMasks++;
      const result = check.catalogue(longest);
      const rejected = new Map(result.rejected.map(row => [row.selection, row.oldMask]));
      counts.profiles += selections.length;
      counts.retained += result.profiles.length;
      counts.rejected += rejected.size;
      for (let index = 0; index < selections.length; index++) {
        const selection = selections[index];
        const edges = fullEdges(longest, selection);
        if (rejected.has(index)) {
          const oldMask = rejected.get(index);
          const independent = [];
          for (let vertex = 0; vertex < 12; vertex++) {
            if (oldMask & (1 << vertex)) independent.push(vertex);
          }
          selection.forEach((choice, offset) => {
            if (!(common[choice].mask & oldMask)) independent.push(12 + offset);
          });
          const available = exceptional.findIndex(pair =>
            pair.every(vertex => !(oldMask & (1 << vertex))));
          if (available >= 0) independent.push(17 + available);
          if (independent.length < 10) throw Error('short independent witness');
          const chosen = new Set(independent.slice(0, 10));
          const cover = [];
          for (let vertex = 0; vertex < 19; vertex++) if (!chosen.has(vertex)) cover.push(vertex);
          if (cover.length !== 9 || edges.some(([a, b]) => chosen.has(a) && chosen.has(b))) {
            throw Error('invalid canonical nine-vertex cover');
          }
          covers++;
        }
        if ((index + mask) % 97 === 0) {
          if (coverAtMost(edges, 9) !== rejected.has(index)) {
            throw Error('independent cover oracle disagrees');
          }
          oracleChecks++;
        }
        if (rejected.has(index) || (index + mask) % 31 !== 0) continue;
        const selectedEdges = new Set(selection.map(choice => common[choice].edge));
        const overlap = longest.filter(edge => selectedEdges.has(edge)).length;
        if (overlap !== 0 && overlap !== 5) continue;
        const sharedRank = overlap === 5 ? 128 : 2;
        const truth = pairs.map((_, edge) => diameterIndices.has(edge) ? 256 : 4);
        for (const edge of selectedEdges) truth[edge] = sharedRank;
        for (const edge of longest) truth[edge] = 128;
        const exact = truth.slice();
        const exactResult = check(exact);
        if (!exactResult.ok || exact.some((domain, edge) => !(domain & truth[edge]))) {
          throw Error('supported exact two-color profile removed');
        }
        exactChecks++;
        const relaxed = truth.map((domain, edge) =>
          diameterIndices.has(edge) || longest.includes(edge) ? domain : domain | 1 | (edge % 2 ? 42 : 84));
        const relaxedResult = check(relaxed);
        if (!relaxedResult.ok || relaxed.some((domain, edge) => !(domain & truth[edge]))) {
          throw Error('supported relaxed two-color profile removed');
        }
        relaxedChecks++;
      }
    }
    rows.push(counts);
  }
  return {rows, canonicalNineCovers: covers, independentCoverOracleChecks: oracleChecks,
    exactDomainChecks: exactChecks, relaxedDomainChecks: relaxedChecks, failures: 0};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
