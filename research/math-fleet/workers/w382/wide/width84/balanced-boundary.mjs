import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {maskCapacities} from '../../census/catalogue_search.mjs';

import {makeCapacity23,searchBoundary} from "./boundary-kernel.mjs";

const expected = JSON.parse(readFileSync(new URL('balanced-boundary.json', import.meta.url), 'utf8'));
const interior = process.argv[2] === 'interior';
if (!interior && process.argv[2] !== 'whole') throw Error('supply geometry: interior or whole');
const capacity = interior ? maskCapacities(20) : makeCapacity23();
const records = interior ? expected.interior : expected.whole;
for (const row of records) {
  const check = searchBoundary(capacity, row.a, row.b, row.leftTarget, row.rightTarget, interior);
  assert.deepEqual(check, row);
  assert.ok(check.complete && check.found === null);
  const control = searchBoundary(capacity, row.a, row.b, 13, 13, interior);
  assert.equal(control.found.length, 26);
  console.log(JSON.stringify(check));
}
