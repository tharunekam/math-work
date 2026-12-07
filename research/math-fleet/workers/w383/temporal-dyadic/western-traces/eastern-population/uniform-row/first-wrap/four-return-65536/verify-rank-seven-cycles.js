'use strict';

const assert = require('node:assert/strict');
const data = require('./rank-seven.json');
const plus = new Set(data.finalWords.filter(row => row.units[0] === 134281).map(row => row.word));
const minus = new Set(data.finalWords.filter(row => row.units[0] === 914295).map(row => row.word));
const unseen = new Set(plus);
const cycles = [];
while (unseen.size > 0) {
  const word = unseen.values().next().value;
  let a = 0, b = word, period = 0;
  const white = [], start = [], finish = [];
  do {
    if (a === 0) {
      white.push(period);
      const state = b >>> 0;
      if (plus.has(state)) {
        start.push([period, state]);
        unseen.delete(state);
      }
      if (minus.has(state)) finish.push([period, state]);
    }
    a ^= (a | b) << 1;
    b ^= a | (b << 1);
    period++;
  } while (a !== 0 || (b >>> 0) !== word);
  const phases = new Set(white);
  const triples = [];
  for (const initial of phases) {
    for (const middle of phases) {
      const d = (middle - initial + period) % period;
      if (d > 0 && phases.has((middle + d) % period)) triples.push([initial, d]);
    }
  }
  cycles.push({word, period, white, start, finish, triples});
}
assert.deepEqual(cycles, data.cycles);
console.log('Both complete 134217728-tick western cycles match their phase and progression tables.');
