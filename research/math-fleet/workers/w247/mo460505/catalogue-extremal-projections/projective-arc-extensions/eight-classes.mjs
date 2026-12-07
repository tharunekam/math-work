import assert from 'node:assert/strict';
import {C, ids, generators, read, exteriorDesign, chart66, chartTemplate, templateGroup, symMutation, fastCharts} from './charts.mjs';

const results = [];
for (let i = 0; i < 3; i++) {
  const d = exteriorDesign(C[i], ids);
  const h = chart66(d);
  const t = chartTemplate(d, h);
  const G = templateGroup(d, t, h, generators[i]);
  const run = symMutation(t, G, 8);
  assert.equal(run.truncated, 0);
  const cache = new Map();
  const rejected = [0, 0, 0], stabilizers = {};
  let labelled = 0;
  for (const assignment of run.representatives) {
    const test = fastCharts(t, assignment, cache);
    assert.equal(test.solutions.length, 0);
    rejected[test.reason]++;
    let stabilizer = 0;
    for (const g of G) {
      if (assignment.every((c, e) => assignment[g.E[e]] === (c < 0 ? -1 : g.P[c]))) stabilizer++;
    }
    labelled += G.length / stabilizer;
    stabilizers[stabilizer] = (stabilizers[stabilizer] || 0) + 1;
  }
  results.push({i, normalized: run.representatives.length, total: labelled, rejected, subsets: run.inputs, nodes: run.nodes, stabilizers});
}
assert.deepEqual(results, JSON.parse(read('eight-class-receipt.json')));
console.log(JSON.stringify(results));
