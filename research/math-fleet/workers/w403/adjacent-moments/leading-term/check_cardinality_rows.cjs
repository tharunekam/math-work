'use strict';

const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const {leading, fast} = require('./fixed_cardinality_301.cjs');
const {censusCase} = require('./direct_cardinality.cjs');
const {independentLeading} = require('./independent_cardinality_leading.cjs');

const maximum = Number(process.argv[2]);
if (!Number.isSafeInteger(maximum) || maximum < 3 || maximum > 1001) {
  throw Error('Maximum must be an integer from 3 to 1001');
}
const output = name => path.join(__dirname, name);
const ledger = output('cardinality-' + maximum + '-progress.jsonl');
const {eligible, cases} = leading(maximum);
assert.deepEqual(independentLeading(maximum), {eligible, cases});
console.log('Both leading filters agree on', cases.length, 'cases from', eligible, 'cardinality pairs.');

function finish(check, parameters, caseNumber) {
  let state = null;
  do {
    state = check(...parameters, 10000, state);
    if (state.pending.length && state.visited % 50000 === 0) {
      console.log('Case', caseNumber, check.name, 'at', state.visited, 'prefixes');
    }
  } while (state.pending.length);
  assert.deepEqual(state.open, [], 'Open prefixes in case ' + caseNumber);
  assert.deepEqual(state.hits, [], 'Collision in case ' + caseNumber);
  return state;
}

fs.writeFileSync(ledger, '');
const rows = [];
const directRows = [];
for (const [i, parameters] of cases.entries()) {
  const primary = finish(fast, parameters, i);
  const direct = finish(censusCase, parameters, i);
  const row = [...parameters, primary.visited, primary.max, primary.fallback, 0, 0];
  const replay = [...parameters, direct.visited, direct.max, 0, 0];
  // Compare traversals separately from the two mathematical exclusion checks.
  fs.appendFileSync(ledger, JSON.stringify({i, row, replay}) + '\n');
  assert.equal(primary.visited, direct.visited, 'Traversal size in case ' + i);
  assert.equal(primary.max, direct.max, 'Maximum exponent in case ' + i);
  rows.push(row);
  directRows.push(replay);
  if ((i + 1) % 100 === 0) console.log('Completed', i + 1, 'of', cases.length);
}
const summary = {
  maximum_cardinality: maximum,
  eligible_cardinality_pairs: eligible,
  surviving_cardinality_pairs: new Set(cases.map(([s,t]) => s + ',' + t)).size,
  nodes: rows.reduce((sum, row) => sum + row[4], 0),
  maximum_exponent_visited: Math.max(...rows.map(row => row[5]))
};
fs.writeFileSync(output('fixed-cardinality-' + maximum + '.json'), JSON.stringify({...summary, rows}) + '\n');
fs.writeFileSync(output('direct-cardinality-' + maximum + '.json'), JSON.stringify({...summary, rows: directRows}) + '\n');
console.log(JSON.stringify({...summary, cases: cases.length, open: 0, hits: 0}));
