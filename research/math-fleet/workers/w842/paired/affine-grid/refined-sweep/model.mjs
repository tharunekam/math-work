import assert from "node:assert/strict";
import {
  capacities,
  refinedTable
} from "../refined-246/verify246.mjs";
import {
  previousTargets,
  additionalTargets as girthTargets
} from "../../girth-six/model.mjs";

export const cutoff = 8001;
export const triangle = n => n * (n - 1) / 2;
export const cellBounds = Array.from({
  length: 161
}, (_, s) => Math.max(...refinedTable(s)));
assert.equal(cellBounds[24], 14);
assert.equal(cellBounds[160], 275);
assert.ok(triangle(160) - 2 * cellBounds[160] > cutoff);

const possible = new Uint8Array(cutoff + 1);
for (let s = 0; s < 160; s++)
  for (let e = 0; e <= cellBounds[s]; e++) {
    const k = triangle(s) - 2 * e;
    if (k >= 0 && k <= cutoff)
      possible[k] = 1;
  }
export const internalGaps = Array.from(possible, (_, k) => k).filter(k => !possible[k]);
assert.equal(internalGaps.length, 1001);
assert.equal(internalGaps.at(-1), 6563);
const gapSet = new Set(internalGaps);
export const shifts = [...new Set(internalGaps.flatMap(k => [k + 1, k + 2]))]
  .filter(m => m >= 3).sort((a, b) => a - b);
assert.equal(shifts.length, 2002);

// Remove the completed degree-six packet and all earlier triangular families.
const prior = new Set([...previousTargets, ...girthTargets]);
assert.equal(prior.size, 1968);
for (let n = 4; triangle(n) <= cutoff + 2; n++)
  for (let h = 0; h <= 3; h++)
    prior.add(triangle(n) + h);
export const targets = shifts.filter(m => !prior.has(m));
export const furtherAfter246 = targets.filter(m => m !== 246);
assert.equal(targets.length, 158);
assert.equal(furtherAfter246.length, 157);
export function shiftFor(m) {
  if (gapSet.has(m - 1))
    return 1;
  if (gapSet.has(m - 2))
    return 2;
  throw Error("target has no hereditary excluded palette");
}

const attained = new Uint8Array(cutoff + 1);
for (let n = 0; n <= 128; n++)
  for (let e = 0; e <= capacities(n); e++) {
    const k = triangle(n) - 2 * e;
    if (k >= 0 && k <= cutoff)
      attained[k] = 1;
  }
export const finiteMissing = Array.from(attained, (_, k) => k).filter(k => !attained[k]);
assert.equal(finiteMissing.length, 1191);
assert.equal(finiteMissing.at(-1), 7505);
export function totalsFor(m) {
  const h = shiftFor(m);
  return finiteMissing.map(k => k + h).filter(c => c > m);
}
export const pairCount = targets.reduce((sum, m) => sum + totalsFor(m).length, 0);
assert.equal(pairCount, 78686);
