import fs from 'node:fs';
import assert from 'node:assert/strict';
import {solveOriginClass} from './origin-class-tools.mjs';
const cases=JSON.parse(fs.readFileSync(new URL('all-origins-four-rank-two.json',import.meta.url)));
for(const row of cases)assert.deepEqual(solveOriginClass(row.line),row);
console.log('Verified every origin on the four selected rank-two curves.');
