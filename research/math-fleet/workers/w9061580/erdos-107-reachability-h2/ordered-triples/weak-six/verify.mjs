import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { solveCNF } from '../../solve.mjs';
import { verifyRUP } from '../../check-rup.mjs';
import { weakCheck, weakCount, weakSixSystem, weakWords } from './formula.mjs';

const here = name => new URL(name, import.meta.url);
const json = path => JSON.parse(readFileSync(path, 'utf8'));
const { table } = json(here('lower-16.json'));
assert.deepEqual(weakCount(16, table), [0, 0, 0, 0, 0]);
const cnf = weakSixSystem(17);
const words = weakWords(17);
assert.deepEqual([cnf.vars, cnf.clauses.length, words.all.length, words.reps.length],
                 [2815, 20440, 11536, 2918]);
const seen = new Set();
for (const path of process.argv.slice(2)) {
  for (const [index, ...expected] of json(path)) {
    assert(Number.isInteger(index) && index >= 0 && index < words.reps.length);
    assert(!seen.has(index), 'overlapping case index ' + index);
    seen.add(index);
    const actual = weakCheck(cnf, words.reps, index, 250000, solveCNF, verifyRUP);
    assert.deepEqual(actual, expected);
    assert(actual[1] !== null, 'unresolved index ' + index);
  }
}
console.log('Verified order 16 lower witness and', seen.size, 'of', words.reps.length,
            'order 17 word orbits.');
